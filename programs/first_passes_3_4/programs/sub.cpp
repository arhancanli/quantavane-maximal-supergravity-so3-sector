// Third and fourth pass. The program of the earlier run is included unchanged (cover.cpp, the same bytes); this file only reads lists, measures the time and prints lines.
// An item of a list is a line "K T I J ...": line K of the list of lines, cell T of that line, then one or more numbers 0..63; every number takes one of the 64 halves (in all six variables) of the box before it.
#define main cover_main
#include "cover.cpp"
#undef main
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
// usage: sub I M LIST ITEMS SECONDS [MODE]       item number n (from 0) belongs to part (((n * 2654435761) mod 2^32) * M) / 2^32; MODE 1: the last test left out (a control only)
// Time: every item may use the time that is left divided by the number of items that are left, so no item is without time because of an earlier one.
static bool item(const std::string&s,const std::vector<Line>&L,Box&b){ std::istringstream w(s); long k,t; int i,m=0; if(!(w>>k>>t)||k<1||k>(long)L.size()) return false; long tot=1; for(int j=0;j<6;j++) tot*=L[k-1].G; if(t<0||t>=tot) return false;
  b=cell(L[k-1],t); while(w>>i){ if(i<0||i>63) return false; piece(b,i); m++; } return m>0&&w.eof(); }
int main(int ac,char**av){ if(ac<6){ printf("usage: sub I M LIST ITEMS SECONDS [MODE]\n"); return 2; }
  long I0=atol(av[1]),M0=atol(av[2]); std::vector<Line> L=lines(av[3]); std::ifstream f(av[4]); double all=atof(av[5]); ctrl=ac>6?atoi(av[6]):0; if(L.empty()||!f||M0<1||I0<0||I0>=M0){ printf("RESULT sub OPEN: arguments\n"); return 2; }
  std::vector<std::string> A; std::string s; for(uint64_t n=0;std::getline(f,s);n++) if((long)(((n*2654435761ULL)%4294967296ULL)*(uint64_t)M0/4294967296ULL)==I0) A.push_back(s);
  long no=0,Tb=0; double most=0; Box b; for(auto&x:A) if(!item(x,L,b)){ printf("RESULT sub OPEN: item %s\n",x.c_str()); return 2; }
  for(size_t q=0;q<A.size();q++){ item(A[q],L,b); std::vector<Box> R; long nb=0; bool ok=false; double t0=now(); if(t0<all){ LIMIT=t0+(all-t0)/double(A.size()-q); nb=run(b,4000000000L,R,1e-9); ok=R.empty(); } Tb+=nb; if(!ok) no++; most=std::max(most,now()-t0);
    printf("%s %s boxes %ld seconds %.1f\n",ok?"PIECE":"OPEN",A[q].c_str(),nb,now()-t0); fflush(stdout); }
  printf("RESULT sub %ld of %ld mode %d %s: %zu items, %ld open, %ld boxes, %.0f s, longest item %.0f s\n",I0,M0,ctrl,no?"OPEN":"PASSED",A.size(),no,Tb,now(),most); return no?1:0; }
