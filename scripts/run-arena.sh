#!/bin/bash
# Run lean4lean for the arena checker.
# Takes a .lean file as $1, extracts module name, runs lean4lean.
set -e

INPUT_FILE="$1"

# Extract the first import line to get the module name
MODULE=$(head -1 "$INPUT_FILE" | sed 's/^import //')

# Run lean4lean with the extracted module name
cd "$(dirname "$0")/.."
exec .lake/build/bin/lean4lean "$MODULE"
