import CycProg

/-! different-means, Theorem 2: the table of 116 symbols. The symbol number i is the line i of the
table (from 0); the phases have 35, 44, 37 symbols. -/
namespace Kol.Cy.Three

def D : Tr (List Nat × List Nat) := .node (.node (.node (.node (.node (.node (.node (.leaf
  ([35,44,45,41,35,44,45,41,35,44,45,41,35,44,45,41],[35,44,45,41,35,44,45,41,35,44,45,41,35,44,45,41]))
  (.leaf ([114],[]))) (.node (.leaf
  ([77,78,77,78,77,78,77,78,77,78,77,78,77,78,77,78],[77,78,77,78,77,78,77,78,77,78,77,78,77,78,77,78]))
  (.leaf ([11],[])))) (.node (.node (.leaf
  ([67,68,67,68,67,68,67,68,67,68,67,68,67,68,67,68],[67,68,67,68,67,68,67,68,67,68,67,68,67,68,67,68]))
  (.leaf ([1],[]))) (.node (.leaf ([106],[])) (.leaf
  ([27,28,27,28,27,28,27,28,27,28,27,28,27,28,27,28],[27,28,27,28,27,28,27,28,27,28,27,28,27,28,27,28])))))
  (.node (.node (.node (.leaf ([44],[])) (.leaf
  ([104,105,104,105,104,105,104,105,104,105,104,105,104,105,104,105],[104,105,104,105,104,105,104,105,104,105,104,105,104,105,104,105])))
  (.node (.leaf ([83],[])) (.leaf
  ([4,5,1,2,4,5,1,2,4,5,1,2,4,5,1,2],[4,5,1,2,4,5,1,2,4,5,1,2,4,5,1,2])))) (.node (.node (.leaf
  ([44,45,41,35,44,45,41,35,44,45,41,35,44,45,41,35],[44,45,41,35,44,45,41,35,44,45,41,35,44,45,41,35]))
  (.leaf ([6],[]))) (.leaf ([110],[]))))) (.node (.node (.node (.node (.leaf ([69],[])) (.leaf
  ([102,103,102,103,102,103,102,103,102,103,102,103,102,103,102,103],[102,103,102,103,102,103,102,103,102,103,102,103,102,103,102,103])))
  (.node (.leaf ([80],[])) (.leaf
  ([16,15,16,15,16,15,16,15,16,15,16,15,16,15,16,15],[16,15,16,15,16,15,16,15,16,15,16,15,16,15,16,15]))))
  (.node (.node (.leaf
  ([42,40,58,57,56,55,62,61,60,59,66,65,64,63,54,51],[42,40,58,57,56,55,62,61,60,59,66,65,64,63,54,51]))
  (.leaf ([4],[]))) (.leaf ([108],[])))) (.node (.node (.node (.leaf ([76],[])) (.leaf
  ([107,106,107,106,107,106,107,106,107,106,107,106,107,106,107,106],[107,106,107,106,107,106,107,106,107,106,107,106,107,106,107,106])))
  (.node (.leaf ([104],[])) (.leaf
  ([6,3,9,7,12,11,14,13,6,3,9,7,12,11,14,13],[6,3,9,7,12,11,14,13,6,3,9,7,12,11,14,13])))) (.node
  (.node (.leaf
  ([75,76,75,76,75,76,75,76,75,76,75,76,75,76,75,76],[75,76,75,76,75,76,75,76,75,76,75,76,75,76,75,76]))
  (.leaf ([9],[]))) (.leaf ([112],[])))))) (.node (.node (.node (.node (.node (.leaf ([41],[]))
  (.leaf ([115],[]))) (.node (.leaf
  ([78,77,78,77,78,77,78,77,78,77,78,77,78,77,78,77],[78,77,78,77,78,77,78,77,78,77,78,77,78,77,78,77]))
  (.leaf ([13],[])))) (.node (.node (.leaf
  ([68,67,68,67,68,67,68,67,68,67,68,67,68,67,68,67],[68,67,68,67,68,67,68,67,68,67,68,67,68,67,68,67]))
  (.leaf ([18],[]))) (.node (.leaf ([107],[])) (.leaf
  ([31,32,31,32,31,32,31,32,31,32,31,32,31,32,31,32],[31,32,31,32,31,32,31,32,31,32,31,32,31,32,31,32])))))
  (.node (.node (.node (.leaf ([45],[])) (.leaf
  ([105,104,105,104,105,104,105,104,105,104,105,104,105,104,105,104],[105,104,105,104,105,104,105,104,105,104,105,104,105,104,105,104])))
  (.node (.leaf ([103],[])) (.leaf
  ([5,1,2,4,5,1,2,4,5,1,2,4,5,1,2,4],[5,1,2,4,5,1,2,4,5,1,2,4,5,1,2,4])))) (.node (.node (.leaf
  ([73,74,73,74,73,74,73,74,73,74,73,74,73,74,73,74],[73,74,73,74,73,74,73,74,73,74,73,74,73,74,73,74]))
  (.leaf ([7],[]))) (.leaf ([111],[]))))) (.node (.node (.node (.node (.leaf ([70],[])) (.leaf
  ([103,102,103,102,103,102,103,102,103,102,103,102,103,102,103,102],[103,102,103,102,103,102,103,102,103,102,103,102,103,102,103,102])))
  (.node (.leaf ([81],[])) (.leaf
  ([3,9,7,12,11,14,13,6,3,9,7,12,11,14,13,6],[3,9,7,12,11,14,13,6,3,9,7,12,11,14,13,6])))) (.node
  (.node (.leaf
  ([43,50,47,37,36,39,38,46,43,50,47,37,36,39,38,46],[43,50,47,37,36,39,38,46,43,50,47,37,36,39,38,46]))
  (.leaf ([5],[]))) (.leaf ([109],[])))) (.node (.node (.node (.leaf ([78],[])) (.leaf
  ([108,109,108,109,108,109,108,109,108,109,108,109,108,109,108,109],[108,109,108,109,108,109,108,109,108,109,108,109,108,109,108,109])))
  (.node (.leaf ([105],[])) (.leaf
  ([22,23,22,23,22,23,22,23,22,23,22,23,22,23,22,23],[22,23,22,23,22,23,22,23,22,23,22,23,22,23,22,23]))))
  (.node (.node (.leaf
  ([76,75,76,75,76,75,76,75,76,75,76,75,76,75,76,75],[76,75,76,75,76,75,76,75,76,75,76,75,76,75,76,75]))
  (.leaf ([10],[]))) (.leaf ([113],[]))))))) (.node (.node (.node (.node (.node (.node (.leaf
  ([67],[])) (.leaf ([99],[]))) (.node (.leaf
  ([52,53,48,49,52,53,48,49,52,53,48,49,52,53,48,49],[52,53,48,49,52,53,48,49,52,53,48,49,52,53,48,49]))
  (.leaf ([12],[])))) (.node (.node (.leaf
  ([41,35,44,45,41,35,44,45,41,35,44,45,41,35,44,45],[41,35,44,45,41,35,44,45,41,35,44,45,41,35,44,45]))
  (.leaf ([2],[]))) (.node (.leaf ([87],[])) (.leaf
  ([30,29,30,29,30,29,30,29,30,29,30,29,30,29,30,29],[30,29,30,29,30,29,30,29,30,29,30,29,30,29,30,29])))))
  (.node (.node (.node (.leaf ([72],[])) (.leaf
  ([85,83,93,91,95,94,82,81,85,83,93,91,95,94,82,81],[85,83,93,91,95,94,82,81,85,83,93,91,95,94,82,81])))
  (.node (.leaf ([102],[])) (.leaf
  ([19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0],[19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0])))) (.node
  (.node (.leaf
  ([72,71,72,71,72,71,72,71,72,71,72,71,72,71,72,71],[72,71,72,71,72,71,72,71,72,71,72,71,72,71,72,71]))
  (.leaf ([21],[]))) (.leaf ([92],[]))))) (.node (.node (.node (.node (.leaf ([42],[])) (.leaf
  ([79,84,87,88,79,84,87,88,79,84,87,88,79,84,87,88],[79,84,87,88,79,84,87,88,79,84,87,88,79,84,87,88])))
  (.node (.leaf ([100],[])) (.leaf
  ([17,18,17,18,17,18,17,18,17,18,17,18,17,18,17,18],[17,18,17,18,17,18,17,18,17,18,17,18,17,18,17,18]))))
  (.node (.node (.leaf
  ([70,69,70,69,70,69,70,69,70,69,70,69,70,69,70,69],[70,69,70,69,70,69,70,69,70,69,70,69,70,69,70,69]))
  (.leaf ([19],[]))) (.leaf ([89],[])))) (.node (.node (.node (.leaf ([51],[])) (.leaf
  ([88,79,84,87,88,79,84,87,88,79,84,87,88,79,84,87],[88,79,84,87,88,79,84,87,88,79,84,87,88,79,84,87])))
  (.node (.leaf ([85],[])) (.leaf
  ([21,20,21,20,21,20,21,20,21,20,21,20,21,20,21,20],[21,20,21,20,21,20,21,20,21,20,21,20,21,20,21,20]))))
  (.node (.node (.leaf
  ([50,47,37,36,39,38,46,43,50,47,37,36,39,38,46,43],[50,47,37,36,39,38,46,43,50,47,37,36,39,38,46,43]))
  (.leaf ([25],[]))) (.leaf ([97],[])))))) (.node (.node (.node (.node (.node (.leaf ([35],[]))
  (.leaf
  ([83,93,91,95,94,82,81,85,83,93,91,95,94,82,81,85],[83,93,91,95,94,82,81,85,83,93,91,95,94,82,81,85])))
  (.node (.leaf ([79],[])) (.leaf ([14],[])))) (.node (.node (.leaf
  ([69,70,69,70,69,70,69,70,69,70,69,70,69,70,69,70],[69,70,69,70,69,70,69,70,69,70,69,70,69,70,69,70]))
  (.leaf ([3],[]))) (.node (.leaf ([88],[])) (.leaf
  ([34,33,34,33,34,33,34,33,34,33,34,33,34,33,34,33],[34,33,34,33,34,33,34,33,34,33,34,33,34,33,34,33])))))
  (.node (.node (.node (.leaf ([49],[])) (.leaf
  ([87,88,79,84,87,88,79,84,87,88,79,84,87,88,79,84],[87,88,79,84,87,88,79,84,87,88,79,84,87,88,79,84])))
  (.node (.leaf ([84],[])) (.leaf
  ([20,21,20,21,20,21,20,21,20,21,20,21,20,21,20,21],[20,21,20,21,20,21,20,21,20,21,20,21,20,21,20,21]))))
  (.node (.node (.leaf
  ([49,52,53,48,49,52,53,48,49,52,53,48,49,52,53,48],[49,52,53,48,49,52,53,48,49,52,53,48,49,52,53,48]))
  (.leaf ([8],[]))) (.leaf ([96],[]))))) (.node (.node (.node (.node (.leaf ([43],[])) (.leaf
  ([84,87,88,79,84,87,88,79,84,87,88,79,84,87,88,79],[84,87,88,79,84,87,88,79,84,87,88,79,84,87,88,79])))
  (.node (.leaf ([101],[])) (.leaf
  ([0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19],[0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19])))) (.node
  (.node (.leaf
  ([71,72,71,72,71,72,71,72,71,72,71,72,71,72,71,72],[71,72,71,72,71,72,71,72,71,72,71,72,71,72,71,72]))
  (.leaf ([20],[]))) (.leaf ([90],[])))) (.node (.node (.node (.leaf
  ([40,58,57,56,55,62,61,60,59,66,65,64,63,54,51,42],[40,58,57,56,55,62,61,60,59,66,65,64,63,54,51,42]))
  (.leaf ([0],[]))) (.node (.leaf ([86],[])) (.leaf
  ([25,24,25,24,25,24,25,24,25,24,25,24,25,24,25,24],[25,24,25,24,25,24,25,24,25,24,25,24,25,24,25,24]))))
  (.node (.node (.leaf
  ([51,42,40,58,57,56,55,62,61,60,59,66,65,64,63,54],[51,42,40,58,57,56,55,62,61,60,59,66,65,64,63,54]))
  (.leaf ([26],[]))) (.leaf ([98],[])))))))

def adj : Tr (List Nat) := .node (.node (.node (.node (.node (.node (.node (.leaf [4,19]) (.leaf
  [63])) (.node (.leaf [13,31]) (.leaf [115]))) (.node (.node (.leaf [15]) (.leaf [101])) (.node
  (.leaf [49,75]) (.leaf [96])))) (.node (.node (.node (.leaf [26]) (.leaf [43,71])) (.node (.leaf
  [58]) (.leaf [85,105]))) (.node (.node (.leaf [9,25]) (.leaf [79,103])) (.leaf [55])))) (.node
  (.node (.node (.node (.leaf [5,20]) (.leaf [40,67])) (.node (.leaf [39]) (.leaf [80]))) (.node
  (.node (.leaf [6,21]) (.leaf [87,107])) (.leaf [53]))) (.node (.node (.node (.leaf [11,27])
  (.leaf [49,75])) (.node (.leaf [45,73]) (.leaf [89,109]))) (.node (.node (.leaf [11,27]) (.leaf
  [110])) (.leaf [59]))))) (.node (.node (.node (.node (.node (.leaf [4,19]) (.leaf [65])) (.node
  (.leaf [33]) (.leaf [109]))) (.node (.node (.leaf [2,17]) (.leaf [81])) (.node (.leaf [47])
  (.leaf [98])))) (.node (.node (.node (.leaf [18]) (.leaf [45,73])) (.node (.leaf [40,67]) (.leaf
  [87,107]))) (.node (.node (.leaf [10]) (.leaf [113])) (.leaf [57])))) (.node (.node (.node
  (.node (.leaf [0,3]) (.leaf [35,69])) (.node (.leaf [46]) (.leaf [79,103]))) (.node (.node
  (.leaf [23]) (.leaf [100])) (.leaf [51,77]))) (.node (.node (.node (.leaf [13,31]) (.leaf
  [51,77])) (.node (.leaf [43,71]) (.leaf [90]))) (.node (.node (.leaf [29]) (.leaf [82])) (.leaf
  [61])))))) (.node (.node (.node (.node (.node (.node (.leaf [2,17]) (.leaf [64])) (.node (.leaf
  [14,34]) (.leaf [112]))) (.node (.node (.leaf [18]) (.leaf [85,105])) (.node (.leaf [52,78])
  (.leaf [97])))) (.node (.node (.node (.leaf [7,22]) (.leaf [74])) (.node (.leaf [35,69]) (.leaf
  [84,104]))) (.node (.node (.leaf [8,24]) (.leaf [106])) (.leaf [56])))) (.node (.node (.node
  (.node (.leaf [1,16]) (.leaf [42,70])) (.node (.leaf [36]) (.leaf [81]))) (.node (.node (.leaf
  [5,20]) (.leaf [83,102])) (.leaf [48]))) (.node (.node (.node (.leaf [6,21]) (.leaf [52,78]))
  (.node (.leaf [41,68]) (.leaf [88,108]))) (.node (.node (.leaf [12,30]) (.leaf [91])) (.leaf
  [60]))))) (.node (.node (.node (.node (.node (.leaf [9,25]) (.leaf [41,68])) (.node (.leaf
  [44,72]) (.leaf [114]))) (.node (.node (.leaf [0,3]) (.leaf [93,111])) (.node (.leaf [42,70])
  (.leaf [99])))) (.node (.node (.node (.leaf [14,34]) (.leaf [50,76])) (.node (.leaf [50,76])
  (.leaf [86,106]))) (.node (.node (.leaf [28]) (.leaf [95])) (.leaf [66])))) (.node (.node (.node
  (.node (.leaf [12,30]) (.leaf [44,72])) (.node (.leaf [38]) (.leaf [83,102]))) (.node (.node
  (.leaf [7,22]) (.leaf [88,108])) (.leaf [62]))) (.node (.node (.node (.leaf [1,16]) (.leaf
  [84,104])) (.node (.leaf [37]) (.leaf [92]))) (.node (.node (.leaf [32]) (.leaf [94])) (.leaf
  [54]))))))

def ph : Tr Nat := .node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node
  (.leaf 0) (.leaf 2))) (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 2)))) (.node
  (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 1) (.leaf 2))) (.node (.node (.leaf 0) (.leaf
  2)) (.leaf 1)))) (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 1) (.leaf 2)))
  (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1))) (.node (.node (.node (.leaf 0) (.leaf 1)) (.node
  (.leaf 1) (.leaf 2))) (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1))))) (.node (.node (.node
  (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 0) (.leaf 2))) (.node (.node (.leaf 0) (.leaf
  2)) (.node (.leaf 1) (.leaf 2)))) (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 1)
  (.leaf 2))) (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)))) (.node (.node (.node (.node (.leaf
  0) (.leaf 1)) (.node (.leaf 1) (.leaf 2))) (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1))) (.node
  (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 1) (.leaf 2))) (.node (.node (.leaf 0) (.leaf
  2)) (.leaf 1)))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf
  0) (.leaf 2))) (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 2)))) (.node (.node
  (.node (.leaf 0) (.leaf 1)) (.node (.leaf 1) (.leaf 2))) (.node (.node (.leaf 0) (.leaf 2))
  (.leaf 1)))) (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 1) (.leaf 2)))
  (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1))) (.node (.node (.node (.leaf 0) (.leaf 1)) (.node
  (.leaf 1) (.leaf 2))) (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1))))) (.node (.node (.node
  (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 1) (.leaf 2))) (.node (.node (.leaf 0) (.leaf
  2)) (.node (.leaf 1) (.leaf 2)))) (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 1)
  (.leaf 2))) (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)))) (.node (.node (.node (.node (.leaf
  0) (.leaf 1)) (.node (.leaf 1) (.leaf 2))) (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1))) (.node
  (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 2))) (.node (.node (.leaf 0) (.leaf
  2)) (.leaf 1))))))

def hb : Tr Bool := .node (.node (.node (.node (.node (.node (.node (.leaf false) (.leaf true))
  (.node (.leaf true) (.leaf false))) (.node (.node (.leaf true) (.leaf false)) (.node (.leaf
  true) (.leaf true)))) (.node (.node (.node (.leaf false) (.leaf true)) (.node (.leaf false)
  (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.leaf true)))) (.node (.node (.node
  (.node (.leaf true) (.leaf true)) (.node (.leaf false) (.leaf true))) (.node (.node (.leaf
  false) (.leaf false)) (.leaf true))) (.node (.node (.node (.leaf true) (.leaf true)) (.node
  (.leaf true) (.leaf false))) (.node (.node (.leaf true) (.leaf false)) (.leaf true))))) (.node
  (.node (.node (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf false)))
  (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf true)))) (.node (.node
  (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf
  true) (.leaf false)) (.leaf true)))) (.node (.node (.node (.node (.leaf true) (.leaf true))
  (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.leaf true)))
  (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf true))) (.node (.node
  (.leaf true) (.leaf false)) (.leaf true)))))) (.node (.node (.node (.node (.node (.node (.leaf
  true) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf
  false)) (.node (.leaf false) (.leaf true)))) (.node (.node (.node (.leaf true) (.leaf false))
  (.node (.leaf true) (.leaf true))) (.node (.node (.leaf true) (.leaf true)) (.leaf false))))
  (.node (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf true) (.leaf true)))
  (.node (.node (.leaf true) (.leaf true)) (.leaf false))) (.node (.node (.node (.leaf false)
  (.leaf false)) (.node (.leaf false) (.leaf true))) (.node (.node (.leaf false) (.leaf true))
  (.leaf false))))) (.node (.node (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf
  false) (.leaf false))) (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf
  true)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true)))
  (.node (.node (.leaf false) (.leaf false)) (.leaf false)))) (.node (.node (.node (.node (.leaf
  false) (.leaf false)) (.node (.leaf true) (.leaf true))) (.node (.node (.leaf true) (.leaf
  true)) (.leaf false))) (.node (.node (.node (.leaf false) (.leaf true)) (.node (.leaf false)
  (.leaf true))) (.node (.node (.leaf false) (.leaf true)) (.leaf false))))))

def ids : Tr Nat := .node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf
  18446744073709551616)) (.node (.leaf 4294967296) (.leaf 79228162514264337593543950336))) (.node
  (.node (.leaf 65536) (.leaf 1208925819614629174706176)) (.node (.leaf 281474976710656) (.leaf
  5192296858534827628530496329220096)))) (.node (.node (.node (.leaf 256) (.leaf
  4722366482869645213696)) (.node (.leaf 1099511627776) (.leaf 20282409603651670423947251286016)))
  (.node (.node (.leaf 16777216) (.leaf 309485009821345068724781056)) (.leaf 72057594037927936))))
  (.node (.node (.node (.node (.leaf 16) (.leaf 295147905179352825856)) (.node (.leaf 68719476736)
  (.leaf 1267650600228229401496703205376))) (.node (.node (.leaf 1048576) (.leaf
  19342813113834066795298816)) (.leaf 4503599627370496))) (.node (.node (.node (.leaf 4096) (.leaf
  75557863725914323419136)) (.node (.leaf 17592186044416) (.leaf
  324518553658426726783156020576256))) (.node (.node (.leaf 268435456) (.leaf
  4951760157141521099596496896)) (.leaf 1152921504606846976))))) (.node (.node (.node (.node
  (.node (.leaf 4) (.leaf 73786976294838206464)) (.node (.leaf 17179869184) (.leaf
  316912650057057350374175801344))) (.node (.node (.leaf 262144) (.leaf
  4835703278458516698824704)) (.node (.leaf 1125899906842624) (.leaf
  20769187434139310514121985316880384)))) (.node (.node (.node (.leaf 1024) (.leaf
  18889465931478580854784)) (.node (.leaf 4398046511104) (.leaf
  81129638414606681695789005144064))) (.node (.node (.leaf 67108864) (.leaf
  1237940039285380274899124224)) (.leaf 288230376151711744)))) (.node (.node (.node (.node (.leaf
  64) (.leaf 1180591620717411303424)) (.node (.leaf 274877906944) (.leaf
  5070602400912917605986812821504))) (.node (.node (.leaf 4194304) (.leaf
  77371252455336267181195264)) (.leaf 18014398509481984))) (.node (.node (.node (.leaf 16384)
  (.leaf 302231454903657293676544)) (.node (.leaf 70368744177664) (.leaf
  1298074214633706907132624082305024))) (.node (.node (.leaf 1073741824) (.leaf
  19807040628566084398385987584)) (.leaf 4611686018427387904)))))) (.node (.node (.node (.node
  (.node (.node (.leaf 2) (.leaf 36893488147419103232)) (.node (.leaf 8589934592) (.leaf
  158456325028528675187087900672))) (.node (.node (.leaf 131072) (.leaf
  2417851639229258349412352)) (.node (.leaf 562949953421312) (.leaf
  10384593717069655257060992658440192)))) (.node (.node (.node (.leaf 512) (.leaf
  9444732965739290427392)) (.node (.leaf 2199023255552) (.leaf 40564819207303340847894502572032)))
  (.node (.node (.leaf 33554432) (.leaf 618970019642690137449562112)) (.leaf
  144115188075855872)))) (.node (.node (.node (.node (.leaf 32) (.leaf 590295810358705651712))
  (.node (.leaf 137438953472) (.leaf 2535301200456458802993406410752))) (.node (.node (.leaf
  2097152) (.leaf 38685626227668133590597632)) (.leaf 9007199254740992))) (.node (.node (.node
  (.leaf 8192) (.leaf 151115727451828646838272)) (.node (.leaf 35184372088832) (.leaf
  649037107316853453566312041152512))) (.node (.node (.leaf 536870912) (.leaf
  9903520314283042199192993792)) (.leaf 2305843009213693952))))) (.node (.node (.node (.node
  (.node (.leaf 8) (.leaf 147573952589676412928)) (.node (.leaf 34359738368) (.leaf
  633825300114114700748351602688))) (.node (.node (.leaf 524288) (.leaf
  9671406556917033397649408)) (.node (.leaf 2251799813685248) (.leaf
  41538374868278621028243970633760768)))) (.node (.node (.node (.leaf 2048) (.leaf
  37778931862957161709568)) (.node (.leaf 8796093022208) (.leaf
  162259276829213363391578010288128))) (.node (.node (.leaf 134217728) (.leaf
  2475880078570760549798248448)) (.leaf 576460752303423488)))) (.node (.node (.node (.node (.leaf
  128) (.leaf 2361183241434822606848)) (.node (.leaf 549755813888) (.leaf
  10141204801825835211973625643008))) (.node (.node (.leaf 8388608) (.leaf
  154742504910672534362390528)) (.leaf 36028797018963968))) (.node (.node (.node (.leaf 32768)
  (.leaf 604462909807314587353088)) (.node (.leaf 140737488355328) (.leaf
  2596148429267413814265248164610048))) (.node (.node (.leaf 2147483648) (.leaf
  39614081257132168796771975168)) (.leaf 9223372036854775808))))))

def su : Tr (List Nat) := .node (.node (.node (.node (.node (.node (.node (.leaf [35,41,44,45])
  (.leaf [114])) (.node (.leaf [77,78]) (.leaf [11]))) (.node (.node (.leaf [67,68]) (.leaf [1]))
  (.node (.leaf [106]) (.leaf [27,28])))) (.node (.node (.node (.leaf [44]) (.leaf [104,105]))
  (.node (.leaf [83]) (.leaf [1,2,4,5]))) (.node (.node (.leaf [35,41,44,45]) (.leaf [6])) (.leaf
  [110])))) (.node (.node (.node (.node (.leaf [69]) (.leaf [102,103])) (.node (.leaf [80]) (.leaf
  [15,16]))) (.node (.node (.leaf [40,42,51,54,55,56,57,58,59,60,61,62,63,64,65,66]) (.leaf [4]))
  (.leaf [108]))) (.node (.node (.node (.leaf [76]) (.leaf [106,107])) (.node (.leaf [104]) (.leaf
  [3,6,7,9,11,12,13,14]))) (.node (.node (.leaf [75,76]) (.leaf [9])) (.leaf [112]))))) (.node
  (.node (.node (.node (.node (.leaf [41]) (.leaf [115])) (.node (.leaf [77,78]) (.leaf [13])))
  (.node (.node (.leaf [67,68]) (.leaf [18])) (.node (.leaf [107]) (.leaf [31,32])))) (.node
  (.node (.node (.leaf [45]) (.leaf [104,105])) (.node (.leaf [103]) (.leaf [1,2,4,5]))) (.node
  (.node (.leaf [73,74]) (.leaf [7])) (.leaf [111])))) (.node (.node (.node (.node (.leaf [70])
  (.leaf [102,103])) (.node (.leaf [81]) (.leaf [3,6,7,9,11,12,13,14]))) (.node (.node (.leaf
  [36,37,38,39,43,46,47,50]) (.leaf [5])) (.leaf [109]))) (.node (.node (.node (.leaf [78]) (.leaf
  [108,109])) (.node (.leaf [105]) (.leaf [22,23]))) (.node (.node (.leaf [75,76]) (.leaf [10]))
  (.leaf [113])))))) (.node (.node (.node (.node (.node (.node (.leaf [67]) (.leaf [99])) (.node
  (.leaf [48,49,52,53]) (.leaf [12]))) (.node (.node (.leaf [35,41,44,45]) (.leaf [2])) (.node
  (.leaf [87]) (.leaf [29,30])))) (.node (.node (.node (.leaf [72]) (.leaf
  [81,82,83,85,91,93,94,95])) (.node (.leaf [102]) (.leaf [0,19]))) (.node (.node (.leaf [71,72])
  (.leaf [21])) (.leaf [92])))) (.node (.node (.node (.node (.leaf [42]) (.leaf [79,84,87,88]))
  (.node (.leaf [100]) (.leaf [17,18]))) (.node (.node (.leaf [69,70]) (.leaf [19])) (.leaf
  [89]))) (.node (.node (.node (.leaf [51]) (.leaf [79,84,87,88])) (.node (.leaf [85]) (.leaf
  [20,21]))) (.node (.node (.leaf [36,37,38,39,43,46,47,50]) (.leaf [25])) (.leaf [97]))))) (.node
  (.node (.node (.node (.node (.leaf [35]) (.leaf [81,82,83,85,91,93,94,95])) (.node (.leaf [79])
  (.leaf [14]))) (.node (.node (.leaf [69,70]) (.leaf [3])) (.node (.leaf [88]) (.leaf [33,34]))))
  (.node (.node (.node (.leaf [49]) (.leaf [79,84,87,88])) (.node (.leaf [84]) (.leaf [20,21])))
  (.node (.node (.leaf [48,49,52,53]) (.leaf [8])) (.leaf [96])))) (.node (.node (.node (.node
  (.leaf [43]) (.leaf [79,84,87,88])) (.node (.leaf [101]) (.leaf [0,19]))) (.node (.node (.leaf
  [71,72]) (.leaf [20])) (.leaf [90]))) (.node (.node (.node (.leaf
  [40,42,51,54,55,56,57,58,59,60,61,62,63,64,65,66]) (.leaf [0])) (.node (.leaf [86]) (.leaf
  [24,25]))) (.node (.node (.leaf [40,42,51,54,55,56,57,58,59,60,61,62,63,64,65,66]) (.leaf [26]))
  (.leaf [98]))))))

def q : Dat.Cl := .node (.node (.node (.node (.node (.node (.node (.leaf
  ([(24,4),(30,4),(33,4),(34,4)],[(24,4),(30,4),(33,4),(34,4)])) (.leaf ([(5,1)],[]))) (.leaf
  ([(62,1)],[]))) (.node (.node (.leaf ([(51,8),(52,8)],[(51,8),(52,8)])) (.leaf
  ([(0,8),(17,8)],[(0,8),(17,8)]))) (.leaf ([(87,1)],[])))) (.node (.node (.node (.leaf
  ([(33,1)],[])) (.leaf ([(20,1)],[]))) (.leaf ([(83,1)],[]))) (.node (.node (.leaf ([(57,1)],[]))
  (.leaf ([(21,8),(23,8)],[(21,8),(23,8)]))) (.leaf ([(79,8),(82,8)],[(79,8),(82,8)]))))) (.node
  (.node (.node (.node (.leaf ([(53,1)],[])) (.leaf ([(8,1)],[]))) (.leaf ([(65,1)],[]))) (.node
  (.node (.leaf ([(51,8),(54,8)],[(51,8),(54,8)])) (.leaf ([(0,8),(19,8)],[(0,8),(19,8)]))) (.leaf
  ([(79,8),(80,8)],[(79,8),(80,8)])))) (.node (.node (.node (.leaf ([(55,1)],[])) (.leaf
  ([(14,1)],[]))) (.leaf ([(85,1)],[]))) (.node (.leaf ([(78,1)],[])) (.leaf ([(16,1)],[]))))))
  (.node (.node (.node (.node (.node (.leaf ([(30,1)],[])) (.leaf ([(6,1)],[]))) (.leaf
  ([(63,1)],[]))) (.node (.node (.leaf
  ([(25,2),(26,2),(27,2),(28,2),(31,2),(32,2),(35,2),(37,2)],[(25,2),(26,2),(27,2),(28,2),(31,2),(32,2),(35,2),(37,2)]))
  (.leaf ([(15,8),(17,8)],[(15,8),(17,8)]))) (.leaf ([(88,1)],[])))) (.node (.node (.node (.leaf
  ([(34,1)],[])) (.leaf ([(12,1)],[]))) (.leaf ([(84,1)],[]))) (.node (.leaf ([(77,1)],[])) (.leaf
  ([(1,1)],[]))))) (.node (.node (.node (.node (.leaf ([(52,1)],[])) (.leaf ([(19,1)],[]))) (.leaf
  ([(66,1)],[]))) (.node (.node (.leaf ([(53,8),(55,8)],[(53,8),(55,8)])) (.leaf
  ([(18,8),(22,8)],[(18,8),(22,8)]))) (.leaf ([(80,8),(81,8)],[(80,8),(81,8)])))) (.node (.node
  (.node (.leaf ([(56,1)],[])) (.leaf ([(0,8),(16,8)],[(0,8),(16,8)]))) (.leaf ([(86,1)],[])))
  (.node (.leaf ([(79,1)],[])) (.leaf ([(4,1)],[]))))))) (.node (.node (.node (.node (.node (.node
  (.leaf ([(51,1)],[])) (.leaf ([(15,1)],[]))) (.leaf ([(81,1)],[]))) (.node (.node (.leaf
  ([(52,8),(53,8)],[(52,8),(53,8)])) (.leaf
  ([(1,4),(2,4),(4,4),(5,4)],[(1,4),(2,4),(4,4),(5,4)]))) (.leaf ([(76,1)],[])))) (.node (.node
  (.node (.leaf ([(54,1)],[])) (.leaf ([(11,1)],[]))) (.leaf ([(69,1)],[]))) (.node (.leaf
  ([(58,1)],[])) (.leaf ([(0,1)],[]))))) (.node (.node (.node (.node (.leaf ([(31,1)],[])) (.leaf
  ([(9,1)],[]))) (.leaf ([(82,1)],[]))) (.node (.node (.leaf
  ([(30,4),(33,4),(34,4),(36,4)],[(30,4),(33,4),(34,4),(36,4)])) (.leaf
  ([(21,8),(22,8)],[(21,8),(22,8)]))) (.leaf
  ([(57,4),(62,4),(65,4),(66,4)],[(57,4),(62,4),(65,4),(66,4)])))) (.node (.node (.node (.leaf
  ([(38,1)],[])) (.leaf ([(15,8),(16,8)],[(15,8),(16,8)]))) (.leaf ([(74,1)],[]))) (.node (.leaf
  ([(61,1)],[])) (.leaf ([(3,1)],[])))))) (.node (.node (.node (.node (.node (.leaf ([(24,1)],[]))
  (.leaf ([(7,1)],[]))) (.leaf ([(64,1)],[]))) (.node (.node (.leaf
  ([(53,8),(54,8)],[(53,8),(54,8)])) (.leaf ([(18,8),(19,8)],[(18,8),(19,8)]))) (.leaf
  ([(59,2),(60,2),(61,2),(63,2),(68,2),(70,2),(71,2),(72,2)],[(59,2),(60,2),(61,2),(63,2),(68,2),(70,2),(71,2),(72,2)]))))
  (.node (.node (.node (.leaf ([(36,1)],[])) (.leaf ([(13,1)],[]))) (.leaf ([(73,1)],[]))) (.node
  (.leaf ([(59,1)],[])) (.leaf ([(2,1)],[]))))) (.node (.node (.node (.node (.leaf ([(32,1)],[]))
  (.leaf ([(10,1)],[]))) (.leaf ([(67,1)],[]))) (.node (.node (.leaf
  ([(53,8),(56,8)],[(53,8),(56,8)])) (.leaf ([(15,8),(23,8)],[(15,8),(23,8)]))) (.leaf
  ([(81,8),(82,8)],[(81,8),(82,8)])))) (.node (.node (.node (.leaf
  ([(29,1),(31,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1)],[(29,1),(31,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1)]))
  (.leaf
  ([(3,2),(6,2),(7,2),(9,2),(11,2),(12,2),(13,2),(14,2)],[(3,2),(6,2),(7,2),(9,2),(11,2),(12,2),(13,2),(14,2)])))
  (.leaf ([(75,1)],[]))) (.node (.leaf ([(80,1)],[])) (.leaf ([(17,1)],[])))))))

def cl : Tr Nat := .node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 48)) (.node
  (.leaf 23) (.leaf 73))) (.node (.node (.leaf 16) (.leaf 58)) (.node (.leaf 33) (.leaf 85))))
  (.node (.node (.node (.leaf 8) (.leaf 54)) (.node (.leaf 29) (.leaf 81))) (.node (.node (.leaf
  0) (.leaf 66)) (.leaf 40)))) (.node (.node (.node (.node (.leaf 4) (.leaf 52)) (.node (.leaf 25)
  (.leaf 77))) (.node (.node (.leaf 15) (.leaf 62)) (.leaf 30))) (.node (.node (.node (.leaf 12)
  (.leaf 55)) (.node (.leaf 33) (.leaf 79))) (.node (.node (.leaf 22) (.leaf 69)) (.leaf 44)))))
  (.node (.node (.node (.node (.node (.leaf 2) (.leaf 50)) (.node (.leaf 23) (.leaf 75))) (.node
  (.node (.leaf 16) (.leaf 60)) (.node (.leaf 37) (.leaf 87)))) (.node (.node (.node (.leaf 10)
  (.leaf 54)) (.node (.leaf 31) (.leaf 81))) (.node (.node (.leaf 20) (.leaf 67)) (.leaf 42))))
  (.node (.node (.node (.node (.leaf 6) (.leaf 52)) (.node (.leaf 27) (.leaf 79))) (.node (.node
  (.leaf 18) (.leaf 64)) (.leaf 37))) (.node (.node (.node (.leaf 14) (.leaf 56)) (.node (.leaf
  31) (.leaf 83))) (.node (.node (.leaf 22) (.leaf 71)) (.leaf 46)))))) (.node (.node (.node
  (.node (.node (.node (.leaf 1) (.leaf 49)) (.node (.leaf 21) (.leaf 74))) (.node (.node (.leaf
  0) (.leaf 59)) (.node (.leaf 36) (.leaf 86)))) (.node (.node (.node (.leaf 9) (.leaf 51)) (.node
  (.leaf 30) (.leaf 80))) (.node (.node (.leaf 19) (.leaf 63)) (.leaf 41)))) (.node (.node (.node
  (.node (.leaf 5) (.leaf 53)) (.node (.leaf 26) (.leaf 78))) (.node (.node (.leaf 17) (.leaf 63))
  (.leaf 34))) (.node (.node (.node (.leaf 13) (.leaf 53)) (.node (.leaf 34) (.leaf 82))) (.node
  (.node (.leaf 18) (.leaf 70)) (.leaf 45))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf
  51)) (.node (.leaf 24) (.leaf 76))) (.node (.node (.leaf 17) (.leaf 61)) (.node (.leaf 38)
  (.leaf 88)))) (.node (.node (.node (.leaf 11) (.leaf 53)) (.node (.leaf 32) (.leaf 82))) (.node
  (.node (.leaf 21) (.leaf 68)) (.leaf 43)))) (.node (.node (.node (.node (.leaf 7) (.leaf 53))
  (.node (.leaf 28) (.leaf 80))) (.node (.node (.leaf 19) (.leaf 65)) (.leaf 39))) (.node (.node
  (.node (.leaf 15) (.leaf 57)) (.node (.leaf 35) (.leaf 84))) (.node (.node (.leaf 15) (.leaf
  72)) (.leaf 47))))))

def cp : Tr Nat := .node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1))
  (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1))) (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf
  1)) (.node (.node (.leaf 1) (.leaf 2)) (.leaf 1)))) (.node (.node (.node (.node (.leaf 0) (.leaf
  2)) (.leaf 1)) (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1))) (.node (.node (.node (.leaf 0)
  (.leaf 2)) (.leaf 1)) (.node (.leaf 1) (.leaf 2))))) (.node (.node (.node (.node (.node (.leaf
  0) (.leaf 2)) (.leaf 1)) (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1))) (.node (.node (.node
  (.leaf 0) (.leaf 2)) (.leaf 1)) (.node (.leaf 1) (.leaf 2)))) (.node (.node (.node (.node (.leaf
  0) (.leaf 2)) (.leaf 1)) (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1))) (.node (.node (.node
  (.leaf 0) (.leaf 2)) (.leaf 1)) (.node (.leaf 1) (.leaf 2)))))) (.node (.node (.node (.node
  (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)) (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)))
  (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)) (.node (.leaf 1) (.leaf 2)))) (.node (.node
  (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)) (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)))
  (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)) (.node (.leaf 1) (.leaf 2))))) (.node
  (.node (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)) (.node (.node (.leaf 0) (.leaf 2))
  (.leaf 1))) (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)) (.node (.leaf 1) (.leaf 2))))
  (.node (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)) (.node (.node (.leaf 0) (.leaf 2))
  (.leaf 1))) (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)) (.node (.leaf 1) (.leaf 2))))))

def V : List Nat := [53229056416, 560981754976, 2688725762400, 7736224463392, 14847980513664,
  19960192630272, 19178267320320, 13170918817792, 6336158892032, 2033599905792, 391915765760,
  34359738368]

def V1 : List Nat := [111262855472, 1169391376528, 5588201715344, 16027613019184, 30656049463552,
  41059364606976, 39295249956864, 26872569921536, 12869320048640, 4110552137728, 788126498816,
  68719476736]

/-- The table: b = 16+16u. -/
def d : Dat := ⟨D,adj,ph,hb,.node (.node (.leaf 0) (.leaf 79)) (.node (.leaf 35) (.leaf 0)),3,16,16⟩

end Kol.Cy.Three
