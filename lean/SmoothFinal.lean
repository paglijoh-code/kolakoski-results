import SmoothRun.C000
import SmoothRun.C001
import SmoothRun.P002
import SmoothRun.P004
import SmoothRun.P006
import SmoothRun.P008
import SmoothRun.P010
import SmoothRun.P012
import SmoothRun.P014
import SmoothRun.P016
import SmoothRun.P018
import SmoothRun.P020
import SmoothRun.P022
import SmoothRun.P024
import SmoothRun.P026
import SmoothRun.P028
import SmoothRun.P030
import SmoothRun.P032
import SmoothRun.P034
import SmoothRun.P036
import SmoothRun.P038
import SmoothRun.P040
import SmoothRun.P042
import SmoothRun.P044
import SmoothRun.P046
import SmoothRun.P048
import SmoothRun.P050
import SmoothRun.P052
import SmoothRun.P054
import SmoothRun.P056
import SmoothRun.P058
import SmoothRun.P060
import SmoothRun.P062
import SmoothRun.P064
import SmoothRun.P066
import SmoothRun.P068
import SmoothRun.P070
import SmoothRun.P072
import SmoothRun.P074
import SmoothRun.P076
import SmoothRun.P078
import SmoothRun.P080
import SmoothRun.P082
import SmoothRun.P084
import SmoothRun.P086
import SmoothRun.P088
import SmoothRun.P090
import SmoothRun.P092
import SmoothRun.P094
import SmoothRun.P096
import SmoothRun.P098
import SmoothRun.P100
import SmoothRun.P102
import SmoothRun.P104
import SmoothRun.P106
import SmoothRun.P108
import SmoothRun.P110
import SmoothRun.P112
import SmoothRun.P114
import SmoothRun.P116
import SmoothRun.P118
import SmoothRun.P120
import SmoothRun.P122
import SmoothRun.P124
import SmoothRun.P126
import SmoothRun.P128
import SmoothRun.P130
import SmoothRun.P132
import SmoothRun.P134
import SmoothRun.P136
import SmoothRun.P138
import SmoothRun.P140
import SmoothRun.P142
import SmoothRun.P144
import SmoothRun.P146
import SmoothRun.P148
import SmoothRun.P150
import SmoothRun.P152
import SmoothRun.P154
import SmoothRun.P156
import SmoothRun.P158
import SmoothRun.P160
import SmoothRun.P162
import SmoothRun.P164
import SmoothRun.P166
import SmoothRun.P168
import SmoothRun.P170
import SmoothRun.P172
import SmoothRun.P174
import SmoothRun.P176
import SmoothRun.P178
import SmoothRun.P180
import SmoothRun.P182
import SmoothRun.P184
import SmoothRun.P186
import SmoothRun.P188
import SmoothRun.P190
import SmoothRun.P192
import SmoothRun.P194
import SmoothRun.P196
import SmoothRun.P198
import SmoothRun.P200
import SmoothRun.P202
import SmoothRun.P204
import SmoothRun.P206
import SmoothRun.P208
import SmoothRun.P210
import SmoothRun.P212
import SmoothRun.P214
import SmoothRun.P216
import SmoothRun.P218
import SmoothRun.P220
import SmoothRun.P222
import SmoothRun.P224
import SmoothRun.P226
import SmoothRun.P228
import SmoothRun.P230
import SmoothRun.P232
import SmoothRun.P234
import SmoothRun.P236
import SmoothRun.P238
import SmoothRun.P240
import SmoothRun.P242
import SmoothRun.P244
import SmoothRun.P246
import SmoothRun.P248
import SmoothRun.P250
import SmoothRun.P252
import SmoothRun.P254
import KolakoskiCore.DensitySmoothSearch
import EndsFinal

/-! Density C and block discrepancy 3(a), from all 256 checked batches of the finite search.
The batches use native_decide, so these theorems trust the Lean compiler. -/
namespace Kol.Serial
open Kol.DB.Finite

private theorem block00 (k : ℕ) (l : 0 ≤ k) (h : k < 16) : chunk26 k ≠ 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  · exact c000
  · exact c001
  · exact c002
  · exact c003
  · exact c004
  · exact c005
  · exact c006
  · exact c007
  · exact c008
  · exact c009
  · exact c010
  · exact c011
  · exact c012
  · exact c013
  · exact c014
  · exact c015

private theorem block01 (k : ℕ) (l : 16 ≤ k) (h : k < 32) : chunk26 k ≠ 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
  · exact c016
  · exact c017
  · exact c018
  · exact c019
  · exact c020
  · exact c021
  · exact c022
  · exact c023
  · exact c024
  · exact c025
  · exact c026
  · exact c027
  · exact c028
  · exact c029
  · exact c030
  · exact c031

private theorem block02 (k : ℕ) (l : 32 ≤ k) (h : k < 48) : chunk26 k ≠ 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 ∨ k = 43 ∨ k = 44 ∨ k = 45 ∨ k = 46 ∨ k = 47 := by omega
  · exact c032
  · exact c033
  · exact c034
  · exact c035
  · exact c036
  · exact c037
  · exact c038
  · exact c039
  · exact c040
  · exact c041
  · exact c042
  · exact c043
  · exact c044
  · exact c045
  · exact c046
  · exact c047

private theorem block03 (k : ℕ) (l : 48 ≤ k) (h : k < 64) : chunk26 k ≠ 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 48 ∨ k = 49 ∨ k = 50 ∨ k = 51 ∨ k = 52 ∨ k = 53 ∨ k = 54 ∨ k = 55 ∨ k = 56 ∨ k = 57 ∨ k = 58 ∨ k = 59 ∨ k = 60 ∨ k = 61 ∨ k = 62 ∨ k = 63 := by omega
  · exact c048
  · exact c049
  · exact c050
  · exact c051
  · exact c052
  · exact c053
  · exact c054
  · exact c055
  · exact c056
  · exact c057
  · exact c058
  · exact c059
  · exact c060
  · exact c061
  · exact c062
  · exact c063

private theorem block04 (k : ℕ) (l : 64 ≤ k) (h : k < 80) : chunk26 k ≠ 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 64 ∨ k = 65 ∨ k = 66 ∨ k = 67 ∨ k = 68 ∨ k = 69 ∨ k = 70 ∨ k = 71 ∨ k = 72 ∨ k = 73 ∨ k = 74 ∨ k = 75 ∨ k = 76 ∨ k = 77 ∨ k = 78 ∨ k = 79 := by omega
  · exact c064
  · exact c065
  · exact c066
  · exact c067
  · exact c068
  · exact c069
  · exact c070
  · exact c071
  · exact c072
  · exact c073
  · exact c074
  · exact c075
  · exact c076
  · exact c077
  · exact c078
  · exact c079

private theorem block05 (k : ℕ) (l : 80 ≤ k) (h : k < 96) : chunk26 k ≠ 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 80 ∨ k = 81 ∨ k = 82 ∨ k = 83 ∨ k = 84 ∨ k = 85 ∨ k = 86 ∨ k = 87 ∨ k = 88 ∨ k = 89 ∨ k = 90 ∨ k = 91 ∨ k = 92 ∨ k = 93 ∨ k = 94 ∨ k = 95 := by omega
  · exact c080
  · exact c081
  · exact c082
  · exact c083
  · exact c084
  · exact c085
  · exact c086
  · exact c087
  · exact c088
  · exact c089
  · exact c090
  · exact c091
  · exact c092
  · exact c093
  · exact c094
  · exact c095

private theorem block06 (k : ℕ) (l : 96 ≤ k) (h : k < 112) : chunk26 k ≠ 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 96 ∨ k = 97 ∨ k = 98 ∨ k = 99 ∨ k = 100 ∨ k = 101 ∨ k = 102 ∨ k = 103 ∨ k = 104 ∨ k = 105 ∨ k = 106 ∨ k = 107 ∨ k = 108 ∨ k = 109 ∨ k = 110 ∨ k = 111 := by omega
  · exact c096
  · exact c097
  · exact c098
  · exact c099
  · exact c100
  · exact c101
  · exact c102
  · exact c103
  · exact c104
  · exact c105
  · exact c106
  · exact c107
  · exact c108
  · exact c109
  · exact c110
  · exact c111

private theorem block07 (k : ℕ) (l : 112 ≤ k) (h : k < 128) : chunk26 k ≠ 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 112 ∨ k = 113 ∨ k = 114 ∨ k = 115 ∨ k = 116 ∨ k = 117 ∨ k = 118 ∨ k = 119 ∨ k = 120 ∨ k = 121 ∨ k = 122 ∨ k = 123 ∨ k = 124 ∨ k = 125 ∨ k = 126 ∨ k = 127 := by omega
  · exact c112
  · exact c113
  · exact c114
  · exact c115
  · exact c116
  · exact c117
  · exact c118
  · exact c119
  · exact c120
  · exact c121
  · exact c122
  · exact c123
  · exact c124
  · exact c125
  · exact c126
  · exact c127

private theorem block08 (k : ℕ) (l : 128 ≤ k) (h : k < 144) : chunk26 k ≠ 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 128 ∨ k = 129 ∨ k = 130 ∨ k = 131 ∨ k = 132 ∨ k = 133 ∨ k = 134 ∨ k = 135 ∨ k = 136 ∨ k = 137 ∨ k = 138 ∨ k = 139 ∨ k = 140 ∨ k = 141 ∨ k = 142 ∨ k = 143 := by omega
  · exact c128
  · exact c129
  · exact c130
  · exact c131
  · exact c132
  · exact c133
  · exact c134
  · exact c135
  · exact c136
  · exact c137
  · exact c138
  · exact c139
  · exact c140
  · exact c141
  · exact c142
  · exact c143

private theorem block09 (k : ℕ) (l : 144 ≤ k) (h : k < 160) : chunk26 k ≠ 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 144 ∨ k = 145 ∨ k = 146 ∨ k = 147 ∨ k = 148 ∨ k = 149 ∨ k = 150 ∨ k = 151 ∨ k = 152 ∨ k = 153 ∨ k = 154 ∨ k = 155 ∨ k = 156 ∨ k = 157 ∨ k = 158 ∨ k = 159 := by omega
  · exact c144
  · exact c145
  · exact c146
  · exact c147
  · exact c148
  · exact c149
  · exact c150
  · exact c151
  · exact c152
  · exact c153
  · exact c154
  · exact c155
  · exact c156
  · exact c157
  · exact c158
  · exact c159

private theorem block10 (k : ℕ) (l : 160 ≤ k) (h : k < 176) : chunk26 k ≠ 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 160 ∨ k = 161 ∨ k = 162 ∨ k = 163 ∨ k = 164 ∨ k = 165 ∨ k = 166 ∨ k = 167 ∨ k = 168 ∨ k = 169 ∨ k = 170 ∨ k = 171 ∨ k = 172 ∨ k = 173 ∨ k = 174 ∨ k = 175 := by omega
  · exact c160
  · exact c161
  · exact c162
  · exact c163
  · exact c164
  · exact c165
  · exact c166
  · exact c167
  · exact c168
  · exact c169
  · exact c170
  · exact c171
  · exact c172
  · exact c173
  · exact c174
  · exact c175

private theorem block11 (k : ℕ) (l : 176 ≤ k) (h : k < 192) : chunk26 k ≠ 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 176 ∨ k = 177 ∨ k = 178 ∨ k = 179 ∨ k = 180 ∨ k = 181 ∨ k = 182 ∨ k = 183 ∨ k = 184 ∨ k = 185 ∨ k = 186 ∨ k = 187 ∨ k = 188 ∨ k = 189 ∨ k = 190 ∨ k = 191 := by omega
  · exact c176
  · exact c177
  · exact c178
  · exact c179
  · exact c180
  · exact c181
  · exact c182
  · exact c183
  · exact c184
  · exact c185
  · exact c186
  · exact c187
  · exact c188
  · exact c189
  · exact c190
  · exact c191

private theorem block12 (k : ℕ) (l : 192 ≤ k) (h : k < 208) : chunk26 k ≠ 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 192 ∨ k = 193 ∨ k = 194 ∨ k = 195 ∨ k = 196 ∨ k = 197 ∨ k = 198 ∨ k = 199 ∨ k = 200 ∨ k = 201 ∨ k = 202 ∨ k = 203 ∨ k = 204 ∨ k = 205 ∨ k = 206 ∨ k = 207 := by omega
  · exact c192
  · exact c193
  · exact c194
  · exact c195
  · exact c196
  · exact c197
  · exact c198
  · exact c199
  · exact c200
  · exact c201
  · exact c202
  · exact c203
  · exact c204
  · exact c205
  · exact c206
  · exact c207

private theorem block13 (k : ℕ) (l : 208 ≤ k) (h : k < 224) : chunk26 k ≠ 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 208 ∨ k = 209 ∨ k = 210 ∨ k = 211 ∨ k = 212 ∨ k = 213 ∨ k = 214 ∨ k = 215 ∨ k = 216 ∨ k = 217 ∨ k = 218 ∨ k = 219 ∨ k = 220 ∨ k = 221 ∨ k = 222 ∨ k = 223 := by omega
  · exact c208
  · exact c209
  · exact c210
  · exact c211
  · exact c212
  · exact c213
  · exact c214
  · exact c215
  · exact c216
  · exact c217
  · exact c218
  · exact c219
  · exact c220
  · exact c221
  · exact c222
  · exact c223

private theorem block14 (k : ℕ) (l : 224 ≤ k) (h : k < 240) : chunk26 k ≠ 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 224 ∨ k = 225 ∨ k = 226 ∨ k = 227 ∨ k = 228 ∨ k = 229 ∨ k = 230 ∨ k = 231 ∨ k = 232 ∨ k = 233 ∨ k = 234 ∨ k = 235 ∨ k = 236 ∨ k = 237 ∨ k = 238 ∨ k = 239 := by omega
  · exact c224
  · exact c225
  · exact c226
  · exact c227
  · exact c228
  · exact c229
  · exact c230
  · exact c231
  · exact c232
  · exact c233
  · exact c234
  · exact c235
  · exact c236
  · exact c237
  · exact c238
  · exact c239

private theorem block15 (k : ℕ) (l : 240 ≤ k) (h : k < 256) : chunk26 k ≠ 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 240 ∨ k = 241 ∨ k = 242 ∨ k = 243 ∨ k = 244 ∨ k = 245 ∨ k = 246 ∨ k = 247 ∨ k = 248 ∨ k = 249 ∨ k = 250 ∨ k = 251 ∨ k = 252 ∨ k = 253 ∨ k = 254 ∨ k = 255 := by omega
  · exact c240
  · exact c241
  · exact c242
  · exact c243
  · exact c244
  · exact c245
  · exact c246
  · exact c247
  · exact c248
  · exact c249
  · exact c250
  · exact c251
  · exact c252
  · exact c253
  · exact c254
  · exact c255

theorem complete : Complete := by
  intro k hk
  obtain h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h :
      (0 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 32) ∨ (32 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 64) ∨ (64 ≤ k ∧ k < 80) ∨ (80 ≤ k ∧ k < 96) ∨ (96 ≤ k ∧ k < 112) ∨ (112 ≤ k ∧ k < 128) ∨ (128 ≤ k ∧ k < 144) ∨ (144 ≤ k ∧ k < 160) ∨ (160 ≤ k ∧ k < 176) ∨ (176 ≤ k ∧ k < 192) ∨ (192 ≤ k ∧ k < 208) ∨ (208 ≤ k ∧ k < 224) ∨ (224 ≤ k ∧ k < 240) ∨ (240 ≤ k ∧ k < 256) := by omega
  · exact block00 k h.1 h.2
  · exact block01 k h.1 h.2
  · exact block02 k h.1 h.2
  · exact block03 k h.1 h.2
  · exact block04 k h.1 h.2
  · exact block05 k h.1 h.2
  · exact block06 k h.1 h.2
  · exact block07 k h.1 h.2
  · exact block08 k h.1 h.2
  · exact block09 k h.1 h.2
  · exact block10 k h.1 h.2
  · exact block11 k h.1 h.2
  · exact block12 k h.1 h.2
  · exact block13 k h.1 h.2
  · exact block14 k h.1 h.2
  · exact block15 k h.1 h.2

theorem live : LiveCheck := live_of_chunks complete

theorem density_run {w : List Bool} (hw : DB.Smooth w) :
    |(d w : ℝ)| ≤ (w.length : ℝ) / 10000 + 2769 := smooth_of_search live hw

theorem share_run {w : List Bool} (hw : DB.Smooth w) (hne : w ≠ []) :
    |(w.count true : ℝ) / w.length - 1/2| ≤ 1/20000 + 1385 / w.length :=
  share_of_search live hw hne

theorem block_run {u v : ℕ} (huv : u ≤ v) :
    |(d (seg u v) : ℝ)| ≤ 100 / 10 ^ 6 * ((v : ℝ) - u) + 2769 := block_of_search live huv

#print axioms complete
#print axioms density_run
#print axioms share_run
#print axioms block_run
end Kol.Serial
