/* Part II of NOTE.md: N(n)/n^d over {1,3} at 120 thresholds n = 1000*exp(0.11 i).
   The counts are exact integers; d is a floating-point value from constant.py.
   Each output line covers 12 thresholds (a factor of about 3.7 in n), ending at the value shown. */
#include <stdio.h>
#include <math.h>
#define T 120  /* thresholds 1000*exp(0.11 i) */
static double th[T]; static long cnt[T+1]; static double X, l0,st;
static void go(long z,long y,long u){ if(z>=X) return; 
 int i=(int)((log((double)z)-l0)/st); if(i<0)i=0; while(i<T&&th[i]<=z)i++; while(i>0&&th[i-1]>z)i--; cnt[i]++;
 go(2*z-u,z,y); go(2*z+u,z,y);}
int main(void){ l0=log(1000.);st=0.11; for(int i=0;i<T;i++)th[i]=floor(exp(l0+st*i))+2; X=th[T-1]; 
 go(8,4,2); double d=1.02919040; long c=0; double lo=9,hi=0;
 for(int i=0;i<T;i++){c+=cnt[i]; double n=th[i]-2,r=(4+4.0*c)/pow(n,d); if(r<lo)lo=r; if(r>hi)hi=r; if(i%12==11){printf("up to n=%.3g: range %.5f %.5f\n",n,lo,hi);lo=9;hi=0;}}
 return 0;}
