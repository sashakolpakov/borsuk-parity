# Large circumradius and four anchors in four dimensions

The [manuscript appendix](../../paper/borsuk.pdf) gives the geometric reduction
and explains the additional inequalities. Run the exact arithmetic check from
the repository root with Python 3.10 or later and assertions enabled.

```sh
python3 -B tools/d4/verify.py
```

The checker verifies the four-anchor case and 57 new rectangles. It uses
the standard library and the unmodified [source](xiang/large.py) and
[data](xiang/large.json) from [Chucheng Xiang's v1.0.0 release](https://zenodo.org/records/25246007)
under the included [MIT license](xiang/LICENSE). Xiang's Theorem 1.1 supplies
the previously covered range.

[Small-radius check](../d4small/README.md) · [Manuscript source](../../paper/borsuk.tex)
