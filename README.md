# png-squeeze-zalyx

Lossless PNG compressor for the [make.fun PNG squeeze bounty](https://make.fun/bounty/png-squeeze-01-run-20261127). It tries several color representations and PNG filter layouts, then runs a bounded search for shorter Deflate streams. Fully transparent pixels keep their original RGB values.

The entry uses Node.js 22.23.4 and no external packages. It reads `/input/<id>/image.png` and writes `/output/<id>/image.png`.

```sh
node --test deflate.test.mjs
# From the unpacked make.fun kit:
node cli/makefun.mjs grade-local --kit . --bot /path/to/png-squeeze-zalyx --driver process
```
