# Interval tests: boxes in six variables, second program
Programs that check, with interval arithmetic, that a system of three equations and several inequalities in six variables has no solution in given boxes. They are tests: nothing is stated here beyond the printed lines. Every job prints one line that begins with RESULT and ends with exit code 1 if anything is open.

**What is different from the first program, and what is the same.** The second program computes the same functions from other formulas: every function is a sum of monomials (`terms.txt`, `terms3p.txt`, `terms3m.txt`), in some cases plus the product of two such sums; the lists were made by exact algebra from another starting point. It has its own interval arithmetic (directed rounding), its own treatment of square roots, its own way to cut boxes, and uses the inverse of the sixth variable where that is larger than 16 in size. It shares with the first program: the list of cells (`list0.txt`, `list3.txt`), the 20 charts and their ranges, the list of tests by which a box may be closed with their constants, the 180 stored points, and the files `programs/lists.py` and `programs/ci.sh` (small changes: the small list, the number of jobs, two more tests). An error in what is shared would not be found by comparing the two.

- `programs/boxes.cpp` (C++17, no libraries): a box is closed if on the whole box one equation has no zero, or one inequality fails, or the tested function is positive, or the box belongs to another chart, or it lies outside the range of the variables; the equations are also used to shrink a box; otherwise it is halved.
- `family.txt`: 0 = the sixth variable lies in [-512, 512]; 3 = it is +1/k or -1/k with 0 <= k <= 1/512. The two families are two runs, on two branches that differ in this file only.
- `shares.txt`: number of jobs of pass 1 for each family; every job has four processes.
- `list0.txt`, `list3.txt`: all lines (chart, signs, family, grid). `programs/lists.py` makes the complete list again, compares it, and joins the shares: every cell of every line must have been closed.
- Pass 1 goes through all cells with a time limit of 120 seconds for each cell; a cell that is not closed is written as a TODO line. The job collect checks that no cell is missing and writes the list `todo.txt`. Pass 2 cuts every cell of that list into 64 fixed pieces and works on them without a limit for the single piece. The job verdict accepts only if every cell was closed in pass 1 or by all of its 64 pieces in pass 2.

`programs/ci.sh test | first I M | collect M | second I M | verdict M P RESULTS...` are the jobs of the workflow.

**How to read the result.** Only the line `RESULT family 0 ALL CLOSED: ...` (and the same for family 3) of the job verdict says that the whole list was closed; a green share alone says nothing. A TODO cell or an open piece is not a solution, only an unfinished search.

**Controls.** The job test compares 18 million enclosures with exact rounding errors, looks at 180 small boxes around stored solutions (with one test left out or with the wrong sign they must stay open, with one changed list they must close), checks values at random points of random boxes, runs both passes on a small list and spoils the files in eight ways; every time the verdict must fail.

**Time.** Measured on one laptop core: 15 of 20000 equal shares of family 0 in 32 s, about 12 core hours in all; 8 of 5000 shares of family 3 in 69 s, about 12 core hours in all. Rare heavy cells can make it longer.
