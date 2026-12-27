import LcDefs

/-! local-comparison, Theorem 4: pruned certificates, replayed by the kernel. -/
namespace Kol.Lc.Ck

def cS1_1e : List (List Bool × List Stp) := [
  ([false,true,true,true,true,true,false],[(5,0,false,0),
    (4,3528053,true,0),(2,14,false,0),(5,13,false,1),(6,885,false,1),(7,3,true,1),(6,2,false,0),
    (4,11,false,0),(3,11,false,0),(4,174,false,0),(6,175797,false,1),(2,11,false,0),
    (1,11,false,0),(0,2,false,0),(1,174,false,0),(2,2734,false,0),(0,42,false,0)]),
  ([false,false,false,false,false,false,true],[(5,30167,true,1),
    (2,117,true,0),(4,7722357,true,0),(3,30,false,0),(6,1909,false,1),(7,215,true,1),
    (6,0,false,0),(4,3,false,0),(3,3,false,0),(4,46,false,0),(6,44725,false,1),(2,3,false,0),
    (1,3,false,0),(0,3,false,0),(2,43,false,0),(4,2862763,false,0),(1,43,false,0),
    (3,2862763,false,0)]),
  ([false,true,false,true,false,true,true],[(5,24468853,true,0),
    (3,0,false,0),(4,2,false,0),(2,2,false,0),(5,715499,false,0),(1,10,false,0),(0,5,true,0),
    (0,2,false,0),(6,12315861649137052395,false,0),(5,2930686650,false,1),(2,682,false,0),
    (3,732670901,true,0),(4,45880159701,true,0),(6,49263446596548220277,true,0),
    (3,11722747221,true,0),(2,175021,false,0)]),
  ([false,true,false,false,false,true,false],[(6,215,true,1),
    (5,0,false,0),(3,3,false,0),(2,213,true,0),(2,3,false,0),(3,46,false,0),(5,2795,false,0),
    (6,175029,false,1),(7,45791979,true,1),(6,175022,false,0),(4,699,false,0),(3,43,false,0),
    (4,11182,false,0),(0,5,true,0),(2,215,true,1),(0,2,false,0),(2,683,false,0),
    (3,2861998,false,0)])]
theorem chkS1_1e : cS1_1e.all (chk hS1_1) = true := by decide +kernel

def cS1_1f : List (List Bool × List Stp) := [
  ([false,false,true,true,true,false,false],[(4,0,false,0),
    (3,853,true,0),(6,43,false,0),(6,102759061609845,true,0),(3,11,false,0),(2,469,true,0),
    (0,213,true,0),(0,3,false,0),(2,174,false,0),(0,46,false,0),(5,184342522603,false,0),
    (5,11521407662,false,1),(6,3146586412274330549,false,1),
    (7,844939585854952663879957227,true,1),(6,3146586412274330542,false,0),(4,180006587,false,0),
    (3,700091,false,0),(4,2880105390,false,0),(6,206214687114810526445237,false,1),
    (2,44731,false,0),(1,699,false,0)]),
  ([false,false,true,true,true,false,true],[(6,3,true,1),
    (4,0,false,0),(5,220533,false,1),(5,2,false,0),(3,853,true,0),(5,3612726645,true,0),
    (3,11,false,0),(2,11,false,0),(2,469,true,0),(3,174,false,0),(0,213,true,0),(1,2,false,0),
    (0,3,false,0),(5,2880351157,true,0),(2,174,false,0),(6,12003274582965,false,1),
    (0,46,false,0),(5,2880351957,true,0),(6,12586345649097322165,false,1),
    (6,786646603068582635,false,0),(3,44805589,true,0),(5,737370101109,true,0),
    (2,45804885,true,0),(1,11181,false,0)])]
theorem chkS1_1f : cS1_1f.all (chk hS1_1) = true := by decide +kernel

end Kol.Lc.Ck
#print axioms Kol.Lc.Ck.chkS1_1e
#print axioms Kol.Lc.Ck.chkS1_1f
