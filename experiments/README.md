# Rule 115 discovery experiments

These are the original Rule 115 research programs and the saved return logs. Run the commands in this directory. The Python programs use only the standard library. The C++ programs use a C++17 compiler. They operate on finite test instances and are independent of the Lean proof.

```bash
python3 rule_structure.py
python3 check_tree.py
python3 half_languages.py
python3 dfa_probe.py

c++ -O3 -std=c++17 rule115_extended.cpp -o rule115_extended
./rule115_extended 5

c++ -O3 -std=c++17 halves.cpp -o halves
./halves
```

- `rule_structure.py` compares scalar Wolfram updates with bit-parallel updates. It exhausts all 262,144 pairs of nine-cell rows.
- `check_tree.py` checks the tree moves, exterior cells and cycle property for all 10,909 states at widths 0 through 12.
- `half_languages.py` and `dfa_probe.py` examine the finite sets of visited words and their prefix/suffix structure.
- `rule115.cpp` and `rule115_extended.cpp` compute first returns on the full window through indices 7 and 8, respectively. For the saved extended run use `./rule115_extended 8`. Its final case uses more than 45 billion physical updates. The columns are the index, observed period, predicted period, match indicator and elapsed seconds.
- `rule_halves.cpp` measures partial returns and records the separator’s physical states at each phase in the full window. Compile with the same flags and run with no arguments.
- `halves.cpp` measures each side’s first return in three-step units through index 13. The two periods at 13 were 89,478,485 and 178,956,969. Elapsed times in the logs vary by machine.
