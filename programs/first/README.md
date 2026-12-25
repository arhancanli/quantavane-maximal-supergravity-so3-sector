# Interval tests: boxes in six variables
Programs that check, with outward rounded interval arithmetic, that a system of three polynomial equations and several inequalities in six variables has no solution in given boxes. They are tests: nothing is stated here beyond the printed lines. Every job prints one line that begins with RESULT and ends with exit code 1 if anything is open.

- `programs/cover.cpp` (C++17, no libraries): branch and bound in 20 charts. A box is closed if on the whole box one equation has no zero, or one inequality fails, or the tested function is positive, or the box belongs to another chart, or it lies outside the range of the variables; the equations are also used to shrink a box; otherwise it is halved. Numbers are stored as value times powers of base variables, so faces where a base variable is 0 are parts of the boxes.
- `family.txt`: 0 = the sixth variable lies in [-512, 512]; 3 = it is +1/k or -1/k with 0 <= k <= 1/512. The two families are two runs.
- `list0.txt`, `list3.txt`: all lines (chart, signs, family, grid). `programs/lists.py` makes the complete list again, compares it, and joins the shares: every cell of every line must have been closed.
- `shares.txt`: number of jobs of pass 1; every job has four processes.
- Pass 1 goes through all cells with a time limit of 120 seconds for each cell; a cell that is not closed is written as a TODO line. The job collect checks that no cell is missing and writes the list `todo.txt`. Pass 2 cuts every cell of that list into 64 fixed pieces (halves in all six variables) and works on them without a limit for the single piece. The job verdict makes the list of all cells again and accepts only if every cell was closed in pass 1 or by all of its 64 pieces in pass 2.
- `points_*.txt`: 180 stored solutions of the equations, as centres of small boxes. With all tests their boxes close; with one test left out, or with the wrong sign, they must stay open; with one changed coefficient they must close.

`programs/ci.sh test | first I M | collect M | second I M | verdict M P RESULTS...` are the jobs of the workflow.

**How to read the result.** Only the line `RESULT family 0 ALL CLOSED: ...` (and the same for family 3) of the job verdict says that the whole list was closed; a green share alone says nothing. A TODO cell or an open piece is not a solution, only an unfinished search.

**Controls of the chain.** The job test runs both passes on a small list (`listT.txt`) and then spoils the files in eight ways (a piece removed, twice, or open; a TODO line or a line of the list for pass 2 removed; a share or a part missing; a wrong number of cells); every time the verdict must fail.

**Time.** Measured on one laptop core with 16 of 20000 equal shares of family 0 (limits: 30 s a cell, 60 s a share): 10 shares took at most 4 s, the others 8, 12, 21, 32, 48 and 60 s (this one stopped at its limit); the mean, 12 s, gives 68 +- 26 core hours in all. Several heavy cells of these shares were used to improve the program, so the true number may be larger: 70 to 150 core hours, one to two and a half hours for pass 1 on 20 machines with 4 cores, plus pass 2. Family 3: about one core hour; 20 in `shares.txt` is enough for it. These were estimates before the runs, and they were too low. Measured afterwards: about 500 core hours for family 0 (147 in pass 1) and about 250 for family 3 (27 in pass 1).


**Accuracy.** Sums, products, quotients and square roots are rounded outward; the job test compares 18 million of them with 80-bit arithmetic. Values of cos, sin, asin, acos from the C library are widened by 1e-12.
