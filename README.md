# png-squeeze-01-run-20261127-v2

Lossless PNG recompressor for make.fun's "Squeeze screenshots into the smallest PNG" bounty: one Node 22 stdlib program (`main.ts`) that re-encodes 1280×720 RGBA screenshots as small as possible — palette/grey colour reduction, per-row filter choice ranked by actual compressed size (with a beam search on small images), and an optimal-parsing DEFLATE (dynamic-programming shortest path over LZ77 parses under true Huffman bit costs, iterated, fixed vs dynamic Huffman blocks) run alongside zlib level 9, keeping whichever stream is smaller. Deterministic: two runs write byte-identical outputs.

Practice set (official kit scorer): **711,570 / 1,000,000** (8/8 answered) vs v1 at 703,048 and the house baseline fixed-paeth 1.0.0 at 420,399.

[![make.fun](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/png-squeeze-01-run-20261127-v2/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/png-squeeze-01-run-20261127-v2/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
