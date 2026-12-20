PYTHON ?= python3
CXX ?= g++
.PHONY: check search examples paper all
all: check search examples
build:
	mkdir -p build
check: | build
	$(PYTHON) Collatz_C0_balance.py > build/balance.txt
	$(PYTHON) Collatz_C_flow.py > build/flow.txt
	diff -u balance.txt build/balance.txt
	diff -u flow.txt build/flow.txt
build/scan: scan.cpp | build
	$(CXX) -std=c++17 -Wall -O3 $< -o $@
search: build/scan
	build/scan blocks > build/blocks.csv
	build/scan bits > build/bits.csv
	diff -u records.csv build/blocks.csv
	diff -u records.csv build/bits.csv
examples: | build
	$(PYTHON) Collatz_Restart_Tests.py --large > build/restarts.txt
	diff -u restarts.txt build/restarts.txt
paper:
	pdflatex -halt-on-error -interaction=nonstopmode collatz-nine.tex
	pdflatex -halt-on-error -interaction=nonstopmode collatz-nine.tex
