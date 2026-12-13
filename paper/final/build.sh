#!/bin/sh
# A normal build refreshes links. Check mode never changes tracked files.
set -eu
cd "$(dirname "$0")"
case "$#" in
  0) mode=build ;;
  1) mode=$1 ;;
  *) echo "usage: $0 [--check|--sync-declarations]" >&2; exit 2 ;;
esac
case "$mode" in
  build|--check|--sync-declarations) ;;
  *) echo "usage: $0 [--check|--sync-declarations]" >&2; exit 2 ;;
esac

typeset_paper() {
  latexmk -g -pdf -interaction=nonstopmode -halt-on-error main.tex
}

typeset_paper
if [ "$mode" = --check ]; then
  python3 gen_lean_index.py --check --pdf main.pdf
  python3 gen_lean_index.py --check --pdf ../PCP-for-PPAD-final.pdf --audit
  exit
fi
if [ "$mode" = --sync-declarations ]; then
  python3 gen_lean_index.py --sync-declarations
else
  python3 gen_lean_index.py
fi
# Force the second pass even when generated inputs did not exist on the first.
typeset_paper
python3 gen_lean_index.py --check --pdf main.pdf
cp main.pdf ../PCP-for-PPAD-final.pdf
