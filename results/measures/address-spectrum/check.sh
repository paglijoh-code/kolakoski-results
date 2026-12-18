#!/usr/bin/env bash
set -e
cd "$(dirname "$0")/code"
python3 -I address_check.py | diff - ../expected/address_check.txt
echo "address-spectrum: check passes"
