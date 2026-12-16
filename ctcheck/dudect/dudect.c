#include <string.h>
#define DUDECT_IMPLEMENTATION
#include "dudect.h"

struct trial { uint8_t coins[64]; size_t index; uint8_t class; };
extern void prepare(void *, const struct trial *, size_t);
extern uint8_t compute(const void *, const struct trial *);
static void *bench;
static bool control;

void prepare_inputs(dudect_config_t *c, uint8_t *data, uint8_t *classes) {
    struct trial *trials = (struct trial *)data;
    randombytes(data, c->number_measurements * c->chunk_size);
    randombytes(classes, c->number_measurements);
    for (size_t i = 0; i < c->number_measurements; i++) {
        classes[i] &= 1;
        if (!classes[i])
            memset(trials[i].coins, 0, sizeof(trials[i].coins));
        trials[i].index = i;
        trials[i].class = classes[i];
    }
    if (!control)
        prepare(bench, trials, c->number_measurements);
}

uint8_t do_one_computation(uint8_t *data) {
    if (control) {
        volatile unsigned sum = 0;
        for (unsigned i = 0; i < data[0]; i++)
            sum += i;
        return (uint8_t)sum;
    }
    return compute(bench, (const struct trial *)data);
}

int run_measurements(void *context, bool is_control) {
    bench = context;
    control = is_control;
    dudect_config_t config = {.chunk_size = sizeof(struct trial), .number_measurements = 40000};
    dudect_ctx_t ctx;
    if (dudect_init(&ctx, &config) != 0)
        return 2;
    bool detected = false;
    for (unsigned batch = 0; batch < 6 && !detected; batch++)
        detected = dudect_main(&ctx) == DUDECT_LEAKAGE_FOUND;
    dudect_free(&ctx);
    return detected == control ? 0 : 1;
}
