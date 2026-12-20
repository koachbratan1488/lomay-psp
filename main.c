#include <pspkernel.h>
#include <pspdisplay.h>
#include <pspdebug.h>
#include <pspctrl.h>
#include <pspgu.h>
#include <pspgum.h>
#include <math.h>
#include <malloc.h>
#include <stdlib.h>
#include <string.h>

PSP_MODULE_INFO("Lomay2", 0, 1, 0);
PSP_MAIN_THREAD_ATTR(THREAD_ATTR_USER | THREAD_ATTR_VFPU);
PSP_HEAP_SIZE_KB(-1024);

static int exitCb(int a, int b, void *c) { sceKernelExitGame(); return 0; }
static int cbThread(SceSize args, void *argp) {
    int id = sceKernelCreateCallback("exit", exitCb, NULL);
    sceKernelRegisterExitCallback(id);
    sceKernelSleepThreadCB();
    return 0;
}
static void setupExit(void) {
    int t = sceKernelCreateThread("cb", cbThread, 0x11, 0xFA0, 0, NULL);
    if (t >= 0) sceKernelStartThread(t, 0, NULL);
}

#define W 64
#define H 24
#define D 64
#define CS 16
#define NC ((W/CS)*(D/CS))
#define ID(x,y,z) ((x)+W*((z)+D*(y)))
#define MAXP 400
#define MAXB 6

typedef struct { float u, v; unsigned c; float x, y, z; } Vtx;
typedef struct { unsigned c; float x, y, z; } Vc;
typedef struct { float x, y, z, vx, vy, vz, t; int c, on; } Part;
typedef struct { signed char x, y, z; unsigned char c; } Vox;
typedef struct {
    int on, sleep, nv, npts, nverts;
    float p[3], v[3], w[3], R[9], k, rest, rad, age;
    float pts[48][3];
    Vox *vox; Vtx *mesh;
} Body;

static unsigned char grid[W*H*D], seen[W*H*D];
static int queue[W*H*D], dirty[NC], count[NC], fall;
static Vtx *mesh[NC];
static Part parts[MAXP], bomb;
static Body bd[MAXB];
static float shake, lx, ly, lz, anim;
static unsigned int __attribute__((aligned(16))) list[262144];
static unsigned __attribute__((aligned(16))) tex[64*32];
static const unsigned pal[] = {0, 0xff3f49b4, 0xffa2d3e3, 0xffffe39f, 0xff40648a, 0xff61564d, 0xff9a9a9a, 0xff6a6a6a};

static int get(int x, int y, int z) {
    if (x < 0 || y < 0 || z < 0 || x >= W || y >= H || z >= D) return 0;
    return grid[ID(x,y,z)];
}
static int solid(float x, float y, float z) {
    return y < 0 || get((int)floorf(x), (int)floorf(y), (int)floorf(z));
}
static void mark(int x, int z) {
    for (int a = -1; a <= 1; a++) for (int b = -1; b <= 1; b++) {
        int i = x + a, k = z + b;
        if (i >= 0 && k >= 0 && i < W && k < D) dirty[i/CS + (W/CS)*(k/CS)] = 1;
    }
}
static float rnd(float a) { return (rand() % 2001 - 1000) / 1000.0f * a; }
static void spawn(float x, float y, float z, int c, float vx, float vy, float vz) {
    static int next;
    Part p = {x, y, z, vx, vy, vz, c >= 6 ? 1.2f : 4.0f, c, 1};
    parts[next] = p;
    next = (next + 1) % MAXP;
}

static unsigned shade(unsigned c, int p) {
    unsigned r = (c & 255) * p / 100, g = ((c >> 8) & 255) * p / 100, b = ((c >> 16) & 255) * p / 100;
    if (r > 255) r = 255; if (g > 255) g = 255; if (b > 255) b = 255;
    return 0xff000000 | (b << 16) | (g << 8) | r;
}
static const signed char N[6][3] = {{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
static const int light[6] = {82, 68, 100, 50, 92, 60};
static const unsigned char F[6][4][3] = {
    {{1,0,0},{1,1,0},{1,1,1},{1,0,1}}, {{0,0,0},{0,0,1},{0,1,1},{0,1,0}},
    {{0,1,0},{0,1,1},{1,1,1},{1,1,0}}, {{0,0,0},{1,0,0},{1,0,1},{0,0,1}},
    {{0,0,1},{1,0,1},{1,1,1},{0,1,1}}, {{0,0,0},{0,1,0},{1,1,0},{1,0,0}}};
static const int TRI[6] = {0,1,2,0,2,3};

static int aoval(int x, int y, int z, int f, const unsigned char *p) {
    int c[3] = {x+N[f][0], y+N[f][1], z+N[f][2]}, ax[2], m = 0, d1[3] = {0,0,0}, d2[3] = {0,0,0};
    for (int i = 0; i < 3; i++) if (!N[f][i]) ax[m++] = i;
    d1[ax[0]] = p[ax[0]] ? 1 : -1;
    d2[ax[1]] = p[ax[1]] ? 1 : -1;
    int s1 = get(c[0]+d1[0], c[1]+d1[1], c[2]+d1[2]) != 0;
    int s2 = get(c[0]+d2[0], c[1]+d2[1], c[2]+d2[2]) != 0;
    int cr = get(c[0]+d1[0]+d2[0], c[1]+d1[1]+d2[1], c[2]+d1[2]+d2[2]) != 0;
    if (s1 && s2) return 55;
    return 100 - 15 * (s1 + s2 + cr);
}
/* все видимые грани одного кубика; o == NULL: только посчитать */
static int emit(Vtx *o, int x, int y, int z, int v, float ox, float oy, float oz, int skipFloor) {
    int n = 0;
    for (int f = 0; f < 6; f++) {
        if (get(x+N[f][0], y+N[f][1], z+N[f][2]) || (skipFloor && f == 3 && y == 0)) continue;
        if (o) {
            int base = light[f] - ((x*7 + y*13 + z*5) & 7), ax[2], m = 0;
            for (int i = 0; i < 3; i++) if (!N[f][i]) ax[m++] = i;
            float tu = v == 1 ? .5f : 0;
            for (int k = 0; k < 6; k++) {
                const unsigned char *p = F[f][TRI[k]];
                Vtx q = {tu + p[ax[0]] * .5f, (float)p[ax[1]], shade(pal[v], base * aoval(x, y, z, f, p) / 100),
                         x + p[0] + ox, y + p[1] + oy, z + p[2] + oz};
                o[n + k] = q;
            }
        }
        n += 6;
    }
    return n;
}
static int faces(int c, Vtx *out) {
    int x0 = (c % (W/CS)) * CS, z0 = (c / (W/CS)) * CS, n = 0;
    for (int y = 0; y < H; y++)
    for (int z = z0; z < z0 + CS; z++)
    for (int x = x0; x < x0 + CS; x++) {
        int v = get(x, y, z);
        if (v) n += emit(out ? out + n : NULL, x, y, z, v, 0, 0, 0, 1);
    }
    return n;
}
static void remesh(int c) {
    free(mesh[c]);
    count[c] = faces(c, NULL);
    mesh[c] = count[c] ? memalign(16, count[c] * sizeof(Vtx)) : NULL;
    if (mesh[c]) faces(c, mesh[c]); else count[c] = 0;
    dirty[c] = 0;
}

/* ---------- твёрдые тела ---------- */
static void freeBody(Body *b) { free(b->vox); free(b->mesh); b->vox = NULL; b->mesh = NULL; b->on = 0; }
static void toWorld(Body *b, float lx_, float ly_, float lz_, float *o) {
    const float *R = b->R;
    o[0] = b->p[0] + R[0]*lx_ + R[1]*ly_ + R[2]*lz_;
    o[1] = b->p[1] + R[3]*lx_ + R[4]*ly_ + R[5]*lz_;
    o[2] = b->p[2] + R[6]*lx_ + R[7]*ly_ + R[8]*lz_;
}
static void bake(Body *b) {
    for (int q = 0; q < b->nv; q++) {
        float w[3]; toWorld(b, b->vox[q].x, b->vox[q].y, b->vox[q].z, w);
        int x = (int)floorf(w[0]), y = (int)floorf(w[1]), z = (int)floorf(w[2]);
        if (x < 0 || z < 0 || x >= W || z >= D) continue;
        if (y < 0) y = 0;
        while (y < H && get(x, y, z)) y++;
        if (y < H) { grid[ID(x,y,z)] = b->vox[q].c; seen[ID(x,y,z)] = 1; mark(x, z); }
    }
}
static void shatter(Body *b) {
    for (int q = 0; q < b->nv; q++) if (rand() % 3 == 0) {
        float w[3]; toWorld(b, b->vox[q].x, b->vox[q].y, b->vox[q].z, w);
        spawn(w[0], w[1], w[2], b->vox[q].c, rnd(6) + b->v[0], rnd(5) + 3, rnd(6) + b->v[2]);
    }
    freeBody(b);
}
static int makeBody(int cnt) {
    int slot = -1;
    for (int k = 0; k < MAXB; k++) if (!bd[k].on) { slot = k; break; }
    if (slot < 0) for (int k = 0; k < MAXB; k++) if (bd[k].sleep) { bake(&bd[k]); freeBody(&bd[k]); slot = k; break; }
    if (slot < 0) return 0;
    Body *b = &bd[slot];
    memset(b, 0, sizeof(Body));
    long sx = 0, sy = 0, sz = 0;
    for (int q = 0; q < cnt; q++) { int i = queue[q]; sx += i % W; sz += (i / W) % D; sy += i / (W*D); }
    int cx = sx / cnt, cy = sy / cnt, cz = sz / cnt;
    b->vox = malloc(cnt * sizeof(Vox));
    int nv = 0, surf = 0;
    for (int q = 0; q < cnt; q++) {
        int i = queue[q], x = i % W, z = (i / W) % D, y = i / (W*D), e = emit(NULL, x, y, z, 1, 0, 0, 0, 0);
        Vox v = {x - cx, y - cy, z - cz, grid[i]};
        b->vox[nv++] = v; b->nverts += e; if (e) surf++;
    }
    b->nv = nv;
    b->mesh = memalign(16, b->nverts * sizeof(Vtx));
    int n = 0, step = surf / 48 + 1, si = 0;
    float rr = 0;
    for (int q = 0; q < cnt; q++) {
        int i = queue[q], x = i % W, z = (i / W) % D, y = i / (W*D);
        int e = emit(b->mesh + n, x, y, z, grid[i], -cx - .5f, -cy - .5f, -cz - .5f, 0);
        n += e;
        float r2 = (float)((x-cx)*(x-cx) + (y-cy)*(y-cy) + (z-cz)*(z-cz));
        rr += r2;
        if (e && (si++ % step) == 0 && b->npts < 48) { b->pts[b->npts][0] = x - cx; b->pts[b->npts][1] = y - cy; b->pts[b->npts][2] = z - cz; b->npts++; }
        if (r2 > b->rad) b->rad = r2;
    }
    b->rad = sqrtf(b->rad) + 1;
    b->k = rr / nv * .67f + 1;
    b->p[0] = cx + .5f; b->p[1] = cy + .5f; b->p[2] = cz + .5f;
    b->R[0] = b->R[4] = b->R[8] = 1;
    b->w[0] = rnd(.3f); b->w[2] = rnd(.3f);
    b->on = 1;
    return 1;
}
static void bodyStep(float dt) {
    for (int k = 0; k < MAXB; k++) {
        Body *b = &bd[k];
        if (!b->on || b->sleep) continue;
        int touch = 0;
        b->age += dt;
        for (int s = 0; s < 2; s++) {
            float h = dt / 2;
            b->v[1] -= 28 * h;
            for (int i = 0; i < 3; i++) b->p[i] += b->v[i] * h;
            float wl = sqrtf(b->w[0]*b->w[0] + b->w[1]*b->w[1] + b->w[2]*b->w[2]);
            if (wl > 1e-4f) {
                float ax = b->w[0]/wl, ay = b->w[1]/wl, az = b->w[2]/wl, th = wl*h, c = cosf(th), sn = sinf(th), t = 1 - c;
                float dR[9] = {t*ax*ax + c, t*ax*ay - sn*az, t*ax*az + sn*ay,
                               t*ax*ay + sn*az, t*ay*ay + c, t*ay*az - sn*ax,
                               t*ax*az - sn*ay, t*ay*az + sn*ax, t*az*az + c}, nR[9];
                for (int r = 0; r < 3; r++) for (int q = 0; q < 3; q++)
                    nR[r*3+q] = dR[r*3]*b->R[q] + dR[r*3+1]*b->R[3+q] + dR[r*3+2]*b->R[6+q];
                memcpy(b->R, nR, sizeof(nR));
            }
            for (int q = 0; q < b->npts; q++) {
                float r[3], w[3], n[3] = {0,0,0};
                toWorld(b, b->pts[q][0], b->pts[q][1], b->pts[q][2], w);
                w[1] -= .5f;
                if (!solid(w[0], w[1], w[2])) continue;
                for (int i = 0; i < 3; i++) r[i] = w[i] - b->p[i];
                for (int f = 0; f < 6; f++) if (!solid(w[0]+N[f][0], w[1]+N[f][1], w[2]+N[f][2])) for (int i = 0; i < 3; i++) n[i] += N[f][i];
                float nl = sqrtf(n[0]*n[0] + n[1]*n[1] + n[2]*n[2]);
                if (nl < .1f) { n[0] = 0; n[1] = 1; n[2] = 0; nl = 1; }
                for (int i = 0; i < 3; i++) n[i] /= nl;
                touch = 1;
                float vel[3] = {b->v[0] + b->w[1]*r[2] - b->w[2]*r[1], b->v[1] + b->w[2]*r[0] - b->w[0]*r[2], b->v[2] + b->w[0]*r[1] - b->w[1]*r[0]};
                float vn = vel[0]*n[0] + vel[1]*n[1] + vel[2]*n[2];
                for (int i = 0; i < 3; i++) b->p[i] += n[i] * .02f;
                if (vn >= 0) continue;
                float rn[3] = {r[1]*n[2] - r[2]*n[1], r[2]*n[0] - r[0]*n[2], r[0]*n[1] - r[1]*n[0]};
                float j = -1.15f * vn / (1 + (rn[0]*rn[0] + rn[1]*rn[1] + rn[2]*rn[2]) / b->k);
                for (int i = 0; i < 3; i++) { b->v[i] += n[i] * j; b->w[i] += rn[i] * j / b->k; }
                b->v[0] *= .99f; b->v[2] *= .99f;
                if (-vn > 12 && shake < .5f) shake = .1f + b->nv / 4000.0f;
            }
        }
        if (touch) { for (int i = 0; i < 3; i++) { b->w[i] *= 1 - dt * 1.6f; b->v[i] *= 1 - dt * .5f; } }
        float vs = b->v[0]*b->v[0] + b->v[1]*b->v[1] + b->v[2]*b->v[2], ws = b->w[0]*b->w[0] + b->w[1]*b->w[1] + b->w[2]*b->w[2];
        b->rest = touch && vs < 6 && ws < .25f ? b->rest + dt : 0;
        if (b->rest > .6f || b->age > 14) { b->sleep = 1; b->v[0] = b->v[1] = b->v[2] = 0; b->w[0] = b->w[1] = b->w[2] = 0; }
        if (b->p[1] < -30) freeBody(b);
    }
}

static void blast(float px, float py, float pz, float r) {
    float dd = sqrtf((px-lx)*(px-lx) + (py-ly)*(py-ly) + (pz-lz)*(pz-lz));
    float sh = 3.0f * r / (dd + 5);
    if (sh > shake) shake = sh > 1.5f ? 1.5f : sh;
    for (int x = px - r; x <= px + r; x++)
    for (int y = py - r; y <= py + r; y++)
    for (int z = pz - r; z <= pz + r; z++) {
        int c = get(x, y, z);
        float dx = x + .5f - px, dy = y + .5f - py, dz = z + .5f - pz;
        if (!c || dx*dx + dy*dy + dz*dz > r*r) continue;
        grid[ID(x,y,z)] = 0;
        mark(x, z);
        fall = 1;
        if (rand() % 3 == 0) spawn(x+.5f, y+.5f, z+.5f, c, dx*3+rnd(2), dy*3+4, dz*3+rnd(2));
        if (rand() % 6 == 0) spawn(x+.5f, y+.5f, z+.5f, 6, rnd(4), 2+rnd(2), rnd(4));
    }
    for (int k = 0; k < MAXB; k++) {
        Body *b = &bd[k];
        if (!b->on) continue;
        float ex = b->p[0] - px, ey = b->p[1] - py, ez = b->p[2] - pz, d = sqrtf(ex*ex + ey*ey + ez*ez);
        if (d > b->rad + r * 1.5f) continue;
        b->sleep = 0; b->rest = 0; b->age = 0;
        if (b->nv < 300 && d < b->rad + r) { shatter(b); continue; }
        float f = 18 * r / (d + 6);
        b->v[0] += ex / (d + .1f) * f; b->v[1] += ey / (d + .1f) * f + 3; b->v[2] += ez / (d + .1f) * f;
    }
}

static int nbrs(int i, int *n) {
    int x = i % W, z = (i / W) % D, y = i / (W*D);
    n[0] = x > 0 ? i-1 : -1;   n[1] = x < W-1 ? i+1 : -1;
    n[2] = z > 0 ? i-W : -1;   n[3] = z < D-1 ? i+W : -1;
    n[4] = y > 0 ? i-W*D : -1; n[5] = y < H-1 ? i+W*D : -1;
    return 6;
}
/* всё, что не связано с землёй, становится твёрдым телом и падает */
static void collapse(void) {
    int head = 0, tail = 0, n[6];
    for (int k = 0; k < MAXB; k++) if (bd[k].on) { bd[k].sleep = 0; bd[k].rest = 0; bd[k].age = 0; }
    memset(seen, 0, sizeof(seen));
    for (int i = 0; i < W*D; i++) if (grid[i]) { seen[i] = 1; queue[tail++] = i; }
    while (head < tail) {
        int i = queue[head++]; nbrs(i, n);
        for (int k = 0; k < 6; k++)
            if (n[k] >= 0 && grid[n[k]] && !seen[n[k]]) { seen[n[k]] = 1; queue[tail++] = n[k]; }
    }
    for (int s = W*D; s < W*H*D; s++) {
        if (!grid[s] || seen[s]) continue;
        int h2 = 0, t2 = 0;
        queue[t2++] = s; seen[s] = 1;
        while (h2 < t2) {
            int i = queue[h2++]; nbrs(i, n);
            for (int k = 0; k < 6; k++)
                if (n[k] >= 0 && grid[n[k]] && !seen[n[k]]) { seen[n[k]] = 1; queue[t2++] = n[k]; }
        }
        int cnt = t2, made = cnt >= 12 ? makeBody(cnt) : 0;
        for (int q = 0; q < cnt; q++) {
            int i = queue[q], x = i % W, z = (i / W) % D, y = i / (W*D);
            if (!made && cnt < 400 && rand() % 3 == 0) spawn(x+.5f, y+.5f, z+.5f, grid[i], rnd(3), 0, rnd(3));
            grid[i] = 0;
            mark(x, z);
        }
    }
    fall = 0;
}

static void house(int x0, int z0, int w, int d, int h, int c) {
    for (int x = x0; x < x0 + w; x++)
    for (int z = z0; z < z0 + d; z++)
    for (int y = 0; y <= h; y++) {
        int wall = x == x0 || z == z0 || x == x0+w-1 || z == z0+d-1;
        if (y == h) grid[ID(x,y,z)] = 5;
        else if (y && y % 6 == 0) grid[ID(x,y,z)] = 4;
        else if (wall) {
            int win = y % 6 >= 2 && y % 6 <= 4 && (x + z) % 5 < 2;
            int door = z == z0+d-1 && y < 5 && abs(x - (x0 + w/2)) < 2;
            grid[ID(x,y,z)] = door ? 0 : win ? 3 : c;
        }
    }
}
static void build(void) {
    for (int k = 0; k < MAXB; k++) if (bd[k].on) freeBody(&bd[k]);
    memset(grid, 0, sizeof(grid));
    memset(parts, 0, sizeof(parts));
    bomb.on = 0; fall = 0;
    house(6, 8, 16, 13, 12, 1);
    house(38, 6, 13, 13, 18, 2);
    house(10, 34, 12, 10, 6, 4);
    house(40, 36, 14, 12, 12, 1);
    for (int i = 0; i < NC; i++) dirty[i] = 1;
}
static int hits(float x, float y, float z) {
    for (float a = -.35f; a <= .36f; a += .7f)
    for (float b = -.35f; b <= .36f; b += .7f)
    for (float h = .05f; h <= 3.3f; h += .8f)
        if (get((int)floorf(x+a), (int)floorf(y+h), (int)floorf(z+b))) return 1;
    return 0;
}
static void maketex(void) {
    srand(7);
    for (int y = 0; y < 32; y++) for (int x = 0; x < 64; x++) {
        int n = 205 + rand() % 51, lx_ = x % 32;
        if (x >= 32) {
            int row = y / 8, off = (row & 1) * 8;
            if (y % 8 == 0 || (lx_ + off) % 16 == 0) n = 140 + rand() % 30;
        }
        tex[y*64 + x] = 0xff000000 | (n << 16) | (n << 8) | n;
    }
}
/* куб заданного размера в данной точке */
static int cube(Vtx *o, float x, float y, float z, float sx, float sy, float sz, unsigned col) {
    int n = 0;
    for (int f = 0; f < 6; f++) for (int k = 0; k < 6; k++) {
        const unsigned char *p = F[f][TRI[k]];
        Vtx q = {.25f, .5f, shade(col, light[f]), x + p[0]*sx, y + p[1]*sy, z + p[2]*sz};
        o[n++] = q;
    }
    return n;
}

int main(void) {
    static const char *tools[] = {"HAMMER", "GUN", "BOMB", "SHOTGUN", "MINIGUN", "ROCKET", "LASER"};
    static const float pw[] = {1, 2, 4};
    int pwi = 0, tool = 0, ground = 1;
    float px = 30, py = 0, pz = 56, vy = 0, yaw = 0, pitch = .1f, cool = 0;
    unsigned old = 0;
    void *draw = (void *)0;

    setupExit();
    pspDebugScreenInitEx(NULL, PSP_DISPLAY_PIXEL_FORMAT_8888, 0);
    sceGuInit();
    sceGuStart(GU_DIRECT, list);
    sceGuDrawBuffer(GU_PSM_8888, (void *)0, 512);
    sceGuDispBuffer(480, 272, (void *)0x88000, 512);
    sceGuDepthBuffer((void *)0x110000, 512);
    sceGuOffset(2048 - 240, 2048 - 136);
    sceGuViewport(2048, 2048, 480, 272);
    sceGuDepthRange(65535, 0);
    sceGuScissor(0, 0, 480, 272);
    sceGuEnable(GU_SCISSOR_TEST);
    sceGuDepthFunc(GU_GEQUAL);
    sceGuEnable(GU_CLIP_PLANES);
    sceGuFog(70.0f, 165.0f, 0xffe6d8b8);
    sceGuFinish();
    sceGuSync(0, 0);
    sceGuDisplay(GU_TRUE);
    sceCtrlSetSamplingCycle(0);
    sceCtrlSetSamplingMode(PSP_CTRL_MODE_ANALOG);
    maketex();
    build();

    for (;;) {
        const float dt = 1.0f / 30;
        SceCtrlData pad;
        sceCtrlReadBufferPositive(&pad, 1);
        unsigned b = pad.Buttons, press = b & ~old;
        old = b;

        if ((b & PSP_CTRL_SELECT) && (b & PSP_CTRL_START)) sceKernelExitGame();
        if ((press & PSP_CTRL_START) && !(b & PSP_CTRL_SELECT)) build();
        if (press & PSP_CTRL_UP) tool = (tool + 1) % 7;
        if (press & PSP_CTRL_DOWN) tool = (tool + 6) % 7;
        if (press & PSP_CTRL_SELECT) pwi = (pwi + 1) % 3;
        if (b & PSP_CTRL_SQUARE) yaw += 2.4f * dt;
        if (b & PSP_CTRL_CIRCLE) yaw -= 2.4f * dt;
        if (b & PSP_CTRL_TRIANGLE) pitch += 1.8f * dt;
        if (b & PSP_CTRL_CROSS) pitch -= 1.8f * dt;
        if (pitch > 1.4f) pitch = 1.4f;
        if (pitch < -1.4f) pitch = -1.4f;

        float ax = (pad.Lx - 128) / 128.0f, ay = (pad.Ly - 128) / 128.0f;
        if (fabsf(ax) < .25f) ax = 0;
        if (fabsf(ay) < .25f) ay = 0;
        float s = sinf(yaw), c = cosf(yaw);
        float nx = px + (c*ax + s*ay) * 8 * dt, nz = pz + (-s*ax + c*ay) * 8 * dt;
        if (!hits(nx, py, pz)) px = nx;
        else if (ground && !hits(nx, floorf(py) + 1, pz)) { px = nx; py = floorf(py) + 1; }
        if (!hits(px, py, nz)) pz = nz;
        else if (ground && !hits(px, floorf(py) + 1, nz)) { pz = nz; py = floorf(py) + 1; }
        if ((press & PSP_CTRL_LTRIGGER) && ground) { vy = 11; ground = 0; }
        vy -= 30 * dt;
        float ny = py + vy * dt;
        if (ny <= 0) { py = 0; vy = 0; ground = 1; }
        else if (hits(px, ny, pz)) { ground = vy < 0; if (ground) py = floorf(ny) + 1; vy = 0; }
        else { py = ny; ground = 0; }
        if (hits(px, py, pz)) py += 10 * dt;

        lx = px; ly = py + 3; lz = pz;
        shake -= shake * 4 * dt; if (shake < .02f) shake = 0;
        anim -= anim * 7 * dt; if (anim < .02f) anim = 0;
        float ex = px + rnd(shake), ey = py + 3 + rnd(shake), ez = pz + rnd(shake);
        float dx = -s * cosf(pitch), dy = sinf(pitch), dz = -c * cosf(pitch);
        cool -= dt;
        float pf = sqrtf(pw[pwi]);
        if ((b & PSP_CTRL_RTRIGGER) && cool <= 0) {
            anim = 1;
            if (tool == 2 || tool == 5) {
                if (!bomb.on) {
                    float sp = tool == 5 ? 42 : 18;
                    Part p = {ex, ey, ez, dx*sp, dy*sp + (tool == 5 ? 0 : 3), dz*sp, tool == 5 ? 4.0f : 2.0f, tool == 5, 1};
                    bomb = p;
                    if (tool == 5 && shake < .6f) shake = .6f;
                }
            } else {
                int rays = tool == 3 ? 7 : 1;
                float reach = tool == 0 ? 7 : tool == 6 ? 90 : 60;
                float spread = tool == 3 ? .14f : tool == 4 ? .04f : 0;
                float rad = tool == 0 ? 2.2f : tool == 3 ? 1.1f : tool == 6 ? 1.4f : 1.2f;
                for (int r = 0; r < rays; r++) {
                    float rx = dx + rnd(spread), ry = dy + rnd(spread), rz = dz + rnd(spread);
                    for (float t = 0; t < reach; t += .2f) {
                        float hx = ex+rx*t, hy = ey+ry*t, hz = ez+rz*t;
                        int hit = get((int)floorf(hx), (int)floorf(hy), (int)floorf(hz));
                        for (int k = 0; k < MAXB && !hit; k++) if (bd[k].on) {
                            float ddx = hx - bd[k].p[0], ddy = hy - bd[k].p[1], ddz = hz - bd[k].p[2];
                            if (ddx*ddx + ddy*ddy + ddz*ddz < 2.5f) hit = 1;
                        }
                        if (hit) { blast(hx, hy, hz, rad * pf); break; }
                    }
                }
                if (tool == 3 || tool == 4) { float k = tool == 3 ? .5f : .2f; if (shake < k) shake = k; }
            }
            cool = tool == 0 ? .4f : tool == 1 ? .15f : tool == 2 ? .6f : tool == 3 ? .8f : tool == 4 ? .06f : tool == 5 ? 1.0f : .05f;
        }
        if (bomb.on) {
            if (!bomb.c) bomb.vy -= 25 * dt;
            float x = bomb.x + bomb.vx*dt, y = bomb.y + bomb.vy*dt, z = bomb.z + bomb.vz*dt;
            if (solid(x, y, z)) {
                if (bomb.c) bomb.t = 0;
                else { bomb.vx *= -.3f; bomb.vy *= -.3f; bomb.vz *= -.3f; }
            } else { bomb.x = x; bomb.y = y; bomb.z = z; }
            bomb.t -= dt;
            if (bomb.t <= 0) { blast(bomb.x, bomb.y, bomb.z, (bomb.c ? 4.0f : 5.0f) * pf); bomb.on = 0; }
        }
        if (fall) collapse();
        bodyStep(dt);
        for (int i = 0; i < NC; i++) if (dirty[i]) remesh(i);

        static Vtx __attribute__((aligned(16))) cubes[(MAXP + 1) * 36];
        int n = 0;
        for (int i = 0; i <= MAXP; i++) {
            Part *p = i < MAXP ? &parts[i] : &bomb;
            if (!p->on) continue;
            float sz = i == MAXP ? .5f : p->c < 6 ? .8f : .45f;
            if (i < MAXP) {
                p->vy -= 25 * dt;
                float x = p->x + p->vx*dt, y = p->y + p->vy*dt, z = p->z + p->vz*dt;
                if (p->c < 6 && solid(x, y - .3f, z)) {
                    if (p->vy < -7) { p->vy *= -.25f; p->vx *= .6f; p->vz *= .6f; }
                    else { p->t = 0; p->x = x; p->y = y; p->z = z; }
                } else if (p->c >= 6 && solid(x, y, z)) { p->t = 0; }
                else { p->x = x; p->y = y; p->z = z; }
                p->t -= dt;
                if (p->t <= 0) {
                    if (p->c < 6) {
                        int ix = (int)floorf(p->x), iy = (int)floorf(p->y), iz = (int)floorf(p->z);
                        while (iy < H && get(ix, iy, iz)) iy++;
                        if (ix >= 0 && iz >= 0 && ix < W && iz < D && iy >= 0 && iy < H) { grid[ID(ix,iy,iz)] = p->c; mark(ix, iz); }
                    }
                    p->on = 0; continue;
                }
            }
            unsigned col = i == MAXP ? (bomb.c ? 0xff1a6aff : 0xff303030) : pal[p->c];
            n += cube(cubes + n, p->x - sz/2, p->y - sz/2, p->z - sz/2, sz, sz, sz, col);
        }

        static Vtx __attribute__((aligned(16))) floorq[16*16*6];
        int m = 0;
        for (int i = -4; i < 12; i++) for (int k = -4; k < 12; k++) for (int j = 0; j < 6; j++) {
            const unsigned char *v = F[2][TRI[j]];
            Vtx q = {v[0] * .5f, (float)v[2], (i + k) & 1 ? 0xff4f8a6a : 0xff488062, (i + v[0]) * 8.0f, 0, (k + v[2]) * 8.0f};
            floorq[m++] = q;
        }
        /* оружие в руках */
        static Vtx __attribute__((aligned(16))) tv[12 * 36];
        int tn = 0;
        switch (tool) {
        case 0: tn += cube(tv + tn, -.08f, -.9f, 0, .16f, 1.5f, .16f, 0xff32648a);
                tn += cube(tv + tn, -.3f, .5f, -.15f, .6f, .38f, .38f, 0xff9a9a9a); break;
        case 2: tn += cube(tv + tn, -.3f, -.3f, -.3f, .6f, .6f, .6f, 0xff303030);
                tn += cube(tv + tn, -.05f, .3f, -.05f, .1f, .25f, .1f, 0xff1a1aff); break;
        case 5: tn += cube(tv + tn, -.25f, -.25f, -2.0f, .5f, .5f, 2.2f, 0xff3c6b4a);
                tn += cube(tv + tn, -.3f, -.3f, -2.1f, .6f, .6f, .25f, 0xff222222); break;
        case 6: tn += cube(tv + tn, -.2f, -.2f, -1.6f, .4f, .4f, 1.7f, 0xffeeeeee);
                tn += cube(tv + tn, -.12f, .05f, -1.6f, .24f, .15f, 1.4f, 0xffffe030); break;
        default: tn += cube(tv + tn, -.22f, -.3f, -1.5f, .44f, .5f, 1.9f, 0xff3a3a3a);
                tn += cube(tv + tn, -.1f, -.7f, -.2f, .2f, .5f, .3f, 0xff32648a);
                if (tool == 4) tn += cube(tv + tn, -.3f, -.4f, -1.2f, .6f, .6f, .6f, 0xff777777);
                if (tool == 3) tn += cube(tv + tn, -.15f, -.5f, -1.2f, .3f, .2f, .8f, 0xff32648a); break;
        }
        sceKernelDcacheWritebackAll();

        sceGuStart(GU_DIRECT, list);
        sceGuClearColor(0xffe6d8b8);
        sceGuClearDepth(0);
        sceGuClear(GU_COLOR_BUFFER_BIT | GU_DEPTH_BUFFER_BIT);
        sceGuDisable(GU_DEPTH_TEST); sceGuDisable(GU_TEXTURE_2D); sceGuDisable(GU_FOG);
        static Vc sky[6];
        const float yy[6] = {0, 0, 150, 0, 150, 150}, xx[6] = {0, 480, 0, 480, 480, 0};
        for (int i = 0; i < 6; i++) { Vc q = {yy[i] > 0 ? 0xffe6d8b8 : 0xffd07f3f, xx[i], yy[i], 0}; sky[i] = q; }
        sky[2].x = 0; sky[4].x = 480; sky[5].x = 0; sky[3].x = 480;
        { Vc a = {0xffd07f3f, 0, 0, 0}, b2 = {0xffd07f3f, 480, 0, 0}, c2 = {0xffe6d8b8, 0, 150, 0}, d2 = {0xffe6d8b8, 480, 150, 0};
          sky[0] = a; sky[1] = b2; sky[2] = c2; sky[3] = b2; sky[4] = d2; sky[5] = c2; }
        sceKernelDcacheWritebackAll();
        sceGuDrawArray(GU_TRIANGLES, GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_2D, 6, 0, sky);
        sceGuEnable(GU_DEPTH_TEST); sceGuEnable(GU_TEXTURE_2D); sceGuEnable(GU_FOG);
        sceGuTexMode(GU_PSM_8888, 0, 0, 0);
        sceGuTexImage(0, 64, 32, 64, tex);
        sceGuTexFunc(GU_TFX_MODULATE, GU_TCC_RGB);
        sceGuTexFilter(GU_NEAREST, GU_NEAREST);
        sceGumMatrixMode(GU_PROJECTION);
        sceGumLoadIdentity();
        sceGumPerspective(65, 16.0f / 9, .3f, 170);
        sceGumMatrixMode(GU_VIEW);
        sceGumLoadIdentity();
        sceGumRotateX(-pitch);
        sceGumRotateY(-yaw);
        ScePspFVector3 eye = {-ex, -ey, -ez};
        sceGumTranslate(&eye);
        sceGumMatrixMode(GU_MODEL);
        sceGumLoadIdentity();
        const int fmt = GU_TEXTURE_32BITF | GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D;
        sceGumDrawArray(GU_TRIANGLES, fmt, m, 0, floorq);
        for (int i = 0; i < NC; i++)
            for (int o = 0; o < count[i]; o += 65532) {
                int part = count[i] - o > 65532 ? 65532 : count[i] - o;
                sceGumDrawArray(GU_TRIANGLES, fmt, part, 0, mesh[i] + o);
            }
        for (int k = 0; k < MAXB; k++) {
            Body *bo = &bd[k];
            if (!bo->on) continue;
            ScePspFMatrix4 mt = {{bo->R[0], bo->R[3], bo->R[6], 0}, {bo->R[1], bo->R[4], bo->R[7], 0},
                                 {bo->R[2], bo->R[5], bo->R[8], 0}, {bo->p[0], bo->p[1], bo->p[2], 1}};
            sceGumLoadMatrix(&mt);
            sceGumDrawArray(GU_TRIANGLES, fmt, bo->nverts, 0, bo->mesh);
        }
        sceGumLoadIdentity();
        if (n) sceGumDrawArray(GU_TRIANGLES, fmt, n, 0, cubes);

        /* оружие поверх всего */
        sceGuClear(GU_DEPTH_BUFFER_BIT);
        sceGuDisable(GU_TEXTURE_2D); sceGuDisable(GU_FOG);
        sceGumMatrixMode(GU_VIEW);
        sceGumLoadIdentity();
        sceGumMatrixMode(GU_MODEL);
        sceGumLoadIdentity();
        ScePspFVector3 off = {.75f, -.75f + (tool == 0 ? anim * .3f : 0), -1.4f + (tool == 0 ? 0 : anim * .3f)};
        sceGumTranslate(&off);
        sceGumRotateX(tool == 0 ? -anim * 1.3f : anim * .15f);
        sceGumDrawArray(GU_TRIANGLES, fmt, tn, 0, tv);
        sceGumLoadIdentity();
        sceGuFinish();
        sceGuSync(0, 0);

        pspDebugScreenSetOffset((int)draw);
        pspDebugScreenEnableBackColor(0);
        pspDebugScreenSetXY(1, 1);
        pspDebugScreenPrintf("%s  x%d", tools[tool], (int)pw[pwi]);
        pspDebugScreenSetXY(33, 16);
        pspDebugScreenPrintf("+");
        sceDisplayWaitVblankStart();
        draw = sceGuSwapBuffers();
    }
    return 0;
}
