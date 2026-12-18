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

PSP_MODULE_INFO("Lomay", 0, 1, 0);
PSP_MAIN_THREAD_ATTR(THREAD_ATTR_USER | THREAD_ATTR_VFPU);
PSP_HEAP_SIZE_KB(-1024);

#define W 64
#define H 24
#define D 64
#define CS 16
#define NC ((W/CS)*(D/CS))
#define ID(x,y,z) ((x)+W*((z)+D*(y)))
#define MAXP 250

typedef struct { unsigned color; float x, y, z; } Vtx;
typedef struct { float x, y, z, vx, vy, vz, t; int c, on; } Part;

static unsigned char grid[W*H*D], seen[W*H*D];
static int queue[W*H*D], dirty[NC], count[NC], fall;
static Vtx *mesh[NC];
static Part parts[MAXP], bomb;
static unsigned int __attribute__((aligned(16))) list[65536];
/* ABGR: кирпич, бежевый, голубой, дерево, крыша */
static const unsigned pal[] = {0, 0xff3f49b4, 0xffa2d3e3, 0xffffe39f, 0xff40648a, 0xff61564d};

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
static void spawn(float x, float y, float z, int c, float vx, float vy, float vz) {
    static int next;
    Part p = {x, y, z, vx, vy, vz, 4.0f, c, 1};
    parts[next] = p;
    next = (next + 1) % MAXP;
}
static float rnd(float a) { return (rand() % 2001 - 1000) / 1000.0f * a; }

static void blast(float px, float py, float pz, float r) {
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
    }
}

/* всё, что не связано с землёй, обваливается */
static void collapse(void) {
    int head = 0, tail = 0;
    memset(seen, 0, sizeof(seen));
    for (int i = 0; i < W*D; i++) if (grid[i]) { seen[i] = 1; queue[tail++] = i; }
    while (head < tail) {
        int i = queue[head++], x = i % W, z = (i / W) % D, y = i / (W*D);
        int n[6] = {x > 0 ? i-1 : -1, x < W-1 ? i+1 : -1, z > 0 ? i-W : -1,
                    z < D-1 ? i+W : -1, y > 0 ? i-W*D : -1, y < H-1 ? i+W*D : -1};
        for (int k = 0; k < 6; k++)
            if (n[k] >= 0 && grid[n[k]] && !seen[n[k]]) { seen[n[k]] = 1; queue[tail++] = n[k]; }
    }
    for (int i = 0; i < W*H*D; i++) if (grid[i] && !seen[i]) {
        int x = i % W, z = (i / W) % D, y = i / (W*D);
        if (rand() % 4 == 0) spawn(x+.5f, y+.5f, z+.5f, grid[i], rnd(3), 0, rnd(3));
        grid[i] = 0;
        mark(x, z);
    }
    fall = 0;
}

static unsigned shade(unsigned c, int p) {
    unsigned r = (c & 255) * p / 100, g = ((c >> 8) & 255) * p / 100, b = ((c >> 16) & 255) * p / 100;
    return 0xff000000 | (b << 16) | (g << 8) | r;
}
static const signed char N[6][3] = {{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
static const int light[6] = {82, 68, 100, 50, 92, 60};
static const unsigned char F[6][4][3] = {
    {{1,0,0},{1,1,0},{1,1,1},{1,0,1}}, {{0,0,0},{0,0,1},{0,1,1},{0,1,0}},
    {{0,1,0},{0,1,1},{1,1,1},{1,1,0}}, {{0,0,0},{1,0,0},{1,0,1},{0,0,1}},
    {{0,0,1},{1,0,1},{1,1,1},{0,1,1}}, {{0,0,0},{0,1,0},{1,1,0},{1,0,0}}};
static const int TRI[6] = {0,1,2,0,2,3};

static int faces(int c, Vtx *out) {
    int x0 = (c % (W/CS)) * CS, z0 = (c / (W/CS)) * CS, n = 0;
    for (int y = 0; y < H; y++)
    for (int z = z0; z < z0 + CS; z++)
    for (int x = x0; x < x0 + CS; x++) {
        int v = get(x, y, z);
        if (!v) continue;
        for (int f = 0; f < 6; f++) {
            if (get(x+N[f][0], y+N[f][1], z+N[f][2]) || (f == 3 && y == 0)) continue;
            if (out) {
                unsigned col = shade(pal[v], light[f] - ((x*7 + y*13 + z*5) & 7));
                for (int k = 0; k < 6; k++) {
                    const unsigned char *p = F[f][TRI[k]];
                    Vtx q = {col, x + p[0], y + p[1], z + p[2]};
                    out[n + k] = q;
                }
            }
            n += 6;
        }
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
    memset(grid, 0, sizeof(grid));
    memset(parts, 0, sizeof(parts));
    bomb.on = 0;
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

int main(void) {
    static const char *tools[] = {"HAMMER", "GUN", "BOMB"};
    float px = 30, py = 0, pz = 56, vy = 0, yaw = 0, pitch = .1f, cool = 0;
    int tool = 0, ground = 1;
    unsigned old = 0;
    void *draw = (void *)0;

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
    sceGuEnable(GU_DEPTH_TEST);
    sceGuDepthFunc(GU_GEQUAL);
    sceGuEnable(GU_CLIP_PLANES);
    sceGuFinish();
    sceGuSync(0, 0);
    sceGuDisplay(GU_TRUE);
    sceCtrlSetSamplingCycle(0);
    sceCtrlSetSamplingMode(PSP_CTRL_MODE_ANALOG);
    build();

    for (;;) {
        const float dt = 1.0f / 30;
        SceCtrlData pad;
        sceCtrlReadBufferPositive(&pad, 1);
        unsigned b = pad.Buttons, press = b & ~old;
        old = b;

        if (press & PSP_CTRL_START) build();
        if (press & PSP_CTRL_UP) tool = (tool + 1) % 3;
        if (press & PSP_CTRL_DOWN) tool = (tool + 2) % 3;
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

        float ex = px, ey = py + 3, ez = pz;
        float dx = -s * cosf(pitch), dy = sinf(pitch), dz = -c * cosf(pitch);
        cool -= dt;
        if ((b & PSP_CTRL_RTRIGGER) && cool <= 0) {
            if (tool == 2) {
                if (!bomb.on) {
                    Part p = {ex, ey, ez, dx*18, dy*18 + 3, dz*18, 2.0f, 0, 1};
                    bomb = p;
                }
            } else {
                float reach = tool ? 60 : 7;
                for (float t = 0; t < reach; t += .2f)
                    if (get((int)floorf(ex+dx*t), (int)floorf(ey+dy*t), (int)floorf(ez+dz*t))) {
                        blast(ex+dx*t, ey+dy*t, ez+dz*t, tool ? 1.2f : 2.2f);
                        break;
                    }
            }
            cool = tool == 1 ? .15f : .4f;
        }
        if (bomb.on) {
            bomb.vy -= 25 * dt;
            float x = bomb.x + bomb.vx*dt, y = bomb.y + bomb.vy*dt, z = bomb.z + bomb.vz*dt;
            if (solid(x, y, z)) { bomb.vx *= -.3f; bomb.vy *= -.3f; bomb.vz *= -.3f; }
            else { bomb.x = x; bomb.y = y; bomb.z = z; }
            bomb.t -= dt;
            if (bomb.t <= 0) { blast(bomb.x, bomb.y, bomb.z, 5); bomb.on = 0; }
        }
        if (fall) collapse();
        for (int i = 0; i < NC; i++) if (dirty[i]) remesh(i);

        static Vtx __attribute__((aligned(16))) cubes[(MAXP + 1) * 36];
        int n = 0;
        for (int i = 0; i <= MAXP; i++) {
            Part *p = i < MAXP ? &parts[i] : &bomb;
            if (!p->on) continue;
            if (i < MAXP) {
                p->vy -= 25 * dt;
                float x = p->x + p->vx*dt, y = p->y + p->vy*dt, z = p->z + p->vz*dt;
                if (solid(x, y - .25f, z)) { p->vy *= -.25f; p->vx *= .6f; p->vz *= .6f; }
                else { p->x = x; p->y = y; p->z = z; }
                p->t -= dt;
                if (p->t <= 0) p->on = 0;
            }
            for (int f = 0; f < 6; f++) for (int k = 0; k < 6; k++) {
                const unsigned char *v = F[f][TRI[k]];
                Vtx q = {shade(i < MAXP ? pal[p->c] : 0xff303030, light[f]),
                         p->x + v[0]*.5f - .25f, p->y + v[1]*.5f - .25f, p->z + v[2]*.5f - .25f};
                cubes[n++] = q;
            }
        }
        sceKernelDcacheWritebackAll();

        static Vtx __attribute__((aligned(16))) floorq[16*16*6];
        int m = 0;
        for (int i = -4; i < 12; i++) for (int k = -4; k < 12; k++) for (int j = 0; j < 6; j++) {
            const unsigned char *v = F[2][TRI[j]];
            Vtx q = {(i + k) & 1 ? 0xff4f8a6a : 0xff488062, (i + v[0]) * 8.0f, 0, (k + v[2]) * 8.0f};
            floorq[m++] = q;
        }
        sceKernelDcacheWritebackAll();

        sceGuStart(GU_DIRECT, list);
        sceGuClearColor(0xffe6c89c);
        sceGuClearDepth(0);
        sceGuClear(GU_COLOR_BUFFER_BIT | GU_DEPTH_BUFFER_BIT);
        sceGumMatrixMode(GU_PROJECTION);
        sceGumLoadIdentity();
        sceGumPerspective(65, 16.0f / 9, .3f, 150);
        sceGumMatrixMode(GU_VIEW);
        sceGumLoadIdentity();
        sceGumRotateX(-pitch);
        sceGumRotateY(-yaw);
        ScePspFVector3 eye = {-ex, -ey, -ez};
        sceGumTranslate(&eye);
        sceGumMatrixMode(GU_MODEL);
        sceGumLoadIdentity();
        const int fmt = GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D;
        sceGumDrawArray(GU_TRIANGLES, fmt, m, 0, floorq);
        for (int i = 0; i < NC; i++)
            for (int o = 0; o < count[i]; o += 65532) {
                int part = count[i] - o > 65532 ? 65532 : count[i] - o;
                sceGumDrawArray(GU_TRIANGLES, fmt, part, 0, mesh[i] + o);
            }
        if (n) sceGumDrawArray(GU_TRIANGLES, fmt, n, 0, cubes);
        sceGuFinish();
        sceGuSync(0, 0);

        pspDebugScreenSetOffset((int)draw);
        pspDebugScreenEnableBackColor(0);
        pspDebugScreenSetXY(1, 1);
        pspDebugScreenPrintf("%s", tools[tool]);
        pspDebugScreenSetXY(33, 16);
        pspDebugScreenPrintf("+");
        sceDisplayWaitVblankStart();
        draw = sceGuSwapBuffers();
    }
    return 0;
}
