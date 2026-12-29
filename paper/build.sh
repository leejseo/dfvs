#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p tmp/pdfs output/pdf
./runlean lake build
./frontier/build.sh
./frontier/env.sh lean -R . paper/Index.lean >tmp/pdfs/index.tsv
python3 paper/index.py
cd paper
for pass in 1 2 3; do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory=../tmp/pdfs main.tex \
        >"../tmp/pdfs/pass-$pass.log" || { tail -30 "../tmp/pdfs/pass-$pass.log"; exit 1; }
done
if grep -E 'undefined references|undefined on input|multiply defined|Overfull' ../tmp/pdfs/main.log; then
    exit 1
fi
cp ../tmp/pdfs/main.pdf ../output/pdf/DFVS.pdf
echo "Built output/pdf/DFVS.pdf"
