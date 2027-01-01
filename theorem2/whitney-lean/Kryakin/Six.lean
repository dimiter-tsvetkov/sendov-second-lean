import WhitneyLean
import Kryakin.Grid

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! Theorem 1 in order 6. Each integer combination is checked over the reals. -/

set_option maxHeartbeats 3200000 in
theorem interior6 {X Y : ℕ → ℝ} {d : ℝ} (G : Window 6 3 6 d X Y) :
    18*d < 6 := by
  have h0 := (abs_le.mp (G.box 0 (by decide))).1
  have h1 := (abs_le.mp (G.box 1 (by decide))).2
  have h2 := (abs_le.mp (G.box 2 (by decide))).1
  have h3 := (abs_le.mp (G.box 4 (by decide))).2
  have h4 := (abs_le.mp (G.box 5 (by decide))).1
  have h5 := (abs_le.mp (G.box 6 (by decide))).2
  have h6 := (abs_le.mp (G.move 3 0 0 1 (by decide) (by decide))).1
  norm_num [gridDiff, gridMean, Finset.sum_range_succ, Nat.choose, G.peak] at h6
  have h : 57*d ≤ 110*(4/25) := by
    linear_combination h0 + 9*h1 + 45*h2 + 45*h3 +
      9*h4 + h5 + 3*h6
  linarith only [h]

set_option maxHeartbeats 3200000 in
theorem first6 {X Y : ℕ → ℝ} {d : ℝ} (G : Grid 6 2 12 d X Y) :
    24*d ≤ 6 := by
  have h0 := (abs_le.mp (G.box 1 (by decide))).1
  have h1 := (abs_le.mp (G.box 3 (by decide))).2
  have h2 := (abs_le.mp (G.box 6 (by decide))).1
  have h3 := (abs_le.mp (G.box 8 (by decide))).2
  have h4 := (abs_le.mp (G.box 9 (by decide))).2
  have h5 := (abs_le.mp (G.box 12 (by decide))).1
  have h6 := (abs_le.mp (G.move 0 1 1 1 (by decide) (by decide))).2
  have h7 := (abs_le.mp (G.move 1 1 2 1 (by decide) (by decide))).2
  have h8 := (abs_le.mp (G.move 3 1 4 1 (by decide) (by decide))).1
  have h9 := (abs_le.mp (G.move 4 1 5 1 (by decide) (by decide))).1
  have h10 := (abs_le.mp (G.move 5 1 6 1 (by decide) (by decide))).1
  have h11 := (abs_le.mp (G.move 2 0 0 1 (by decide) (by decide))).2
  have h12 := (abs_le.mp (G.move 1 1 0 2 (by decide) (by decide))).2
  norm_num [gridDiff, gridMean, Finset.sum_range_succ, Nat.choose, G.peak, G.zero] at h6 h7 h8 h9 h10 h11 h12
  have h : 11699208*d ≤ 16719615*(4/25) := by
    linear_combination 8520552*h0 + 7828128*h1 + 316008*h2 + 24057*h3 +
      27720*h4 + 3150*h5 + 465621*h6 + 255403*h7 +
      65960*h8 + 30590*h9 + 4370*h10 + 913168*h11 +
      37600*h12
  linarith only [h]

set_option maxHeartbeats 3200000 in
theorem second6 {X Y : ℕ → ℝ} {d : ℝ} (G : Grid 6 2 24 d X Y) :
    38*d ≤ 6 := by
  have h0 := (abs_le.mp (G.box 1 (by decide))).1
  have h1 := (abs_le.mp (G.box 5 (by decide))).2
  have h2 := (abs_le.mp (G.box 11 (by decide))).1
  have h3 := (abs_le.mp (G.box 17 (by decide))).2
  have h4 := (abs_le.mp (G.box 22 (by decide))).1
  have h5 := (abs_le.mp (G.box 24 (by decide))).2
  have h6 := (abs_le.mp (G.move 0 1 1 1 (by decide) (by decide))).2
  have h7 := (abs_le.mp (G.move 2 1 3 1 (by decide) (by decide))).1
  have h8 := (abs_le.mp (G.move 6 1 7 1 (by decide) (by decide))).2
  have h9 := (abs_le.mp (G.move 14 1 15 1 (by decide) (by decide))).1
  have h10 := (abs_le.mp (G.move 15 1 16 1 (by decide) (by decide))).2
  have h11 := (abs_le.mp (G.move 17 1 18 1 (by decide) (by decide))).2
  have h12 := (abs_le.mp (G.move 0 2 1 2 (by decide) (by decide))).1
  have h13 := (abs_le.mp (G.move 1 2 2 2 (by decide) (by decide))).1
  have h14 := (abs_le.mp (G.move 2 2 3 2 (by decide) (by decide))).1
  have h15 := (abs_le.mp (G.move 4 2 5 2 (by decide) (by decide))).2
  have h16 := (abs_le.mp (G.move 5 2 6 2 (by decide) (by decide))).1
  have h17 := (abs_le.mp (G.move 10 2 11 2 (by decide) (by decide))).1
  have h18 := (abs_le.mp (G.move 11 2 12 2 (by decide) (by decide))).1
  have h19 := (abs_le.mp (G.move 0 3 1 3 (by decide) (by decide))).1
  have h20 := (abs_le.mp (G.move 3 3 4 3 (by decide) (by decide))).1
  have h21 := (abs_le.mp (G.move 4 3 5 3 (by decide) (by decide))).1
  have h22 := (abs_le.mp (G.move 5 3 6 3 (by decide) (by decide))).1
  have h23 := (abs_le.mp (G.move 2 0 0 1 (by decide) (by decide))).2
  have h24 := (abs_le.mp (G.move 1 1 0 2 (by decide) (by decide))).1
  norm_num [gridDiff, gridMean, Finset.sum_range_succ, Nat.choose, G.peak, G.zero] at h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  have h : 7599590364282828944*d ≤ 6320311825986067392*(4/25) := by
    linear_combination 1369180403299320480*h0 + 3491777560214106240*h1 + 782828042004933120*h2 + 370874297763257376*h3 +
      216854589589502976*h4 + 88796933114947200*h5 + 16676598786857352*h6 + 9308841017560161*h7 +
      219340556991832395*h8 + 6478582317639886*h9 + 20547176315448984*h10 + 8782238229247270*h11 +
      640609496243913195*h12 + 185077914515897964*h13 + 127270860525405795*h14 + 206949939043578969*h15 +
      53794710732708064*h16 + 8921364811913295*h17 + 34256525944468604*h18 + 555879674576166501*h19 +
      229762248946413882*h20 + 27182138927550285*h21 + 63322645399725866*h22 + 484841573138333208*h23 +
      645193970734498500*h24
  linarith only [h]

set_option maxHeartbeats 3200000 in
theorem endPt6 {X Y : ℕ → ℝ} {d : ℝ} (G : Grid 6 2 38 d X Y) :
    False := by
  have h0 := (abs_le.mp (G.inc 3 (by decide))).2
  have h1 := (abs_le.mp (G.inc 13 (by decide))).1
  have h2 := (abs_le.mp (G.inc 23 (by decide))).2
  have h3 := (abs_le.mp (G.inc 24 (by decide))).2
  have h4 := (abs_le.mp (G.inc 33 (by decide))).1
  have h5 := (abs_le.mp (G.inc 37 (by decide))).2
  have h6 := (abs_le.mp (G.move 2 0 0 1 (by decide) (by decide))).2
  have h7 := (abs_le.mp (G.move 5 0 0 2 (by decide) (by decide))).1
  have h8 := (abs_le.mp (G.move 37 0 26 2 (by decide) (by decide))).1
  have h9 := (abs_le.mp (G.move 0 1 1 1 (by decide) (by decide))).1
  have h10 := (abs_le.mp (G.move 1 1 0 2 (by decide) (by decide))).1
  have h11 := (abs_le.mp (G.move 1 1 0 3 (by decide) (by decide))).1
  have h12 := (abs_le.mp (G.move 5 1 6 1 (by decide) (by decide))).1
  have h13 := (abs_le.mp (G.move 27 1 20 3 (by decide) (by decide))).1
  have h14 := (abs_le.mp (G.move 30 1 31 1 (by decide) (by decide))).1
  have h15 := (abs_le.mp (G.move 31 1 20 3 (by decide) (by decide))).1
  have h16 := (abs_le.mp (G.move 0 2 1 2 (by decide) (by decide))).1
  have h17 := (abs_le.mp (G.move 0 2 1 3 (by decide) (by decide))).1
  have h18 := (abs_le.mp (G.move 4 2 5 2 (by decide) (by decide))).2
  have h19 := (abs_le.mp (G.move 10 2 11 2 (by decide) (by decide))).1
  have h20 := (abs_le.mp (G.move 11 2 4 4 (by decide) (by decide))).1
  have h21 := (abs_le.mp (G.move 13 2 14 2 (by decide) (by decide))).2
  have h22 := (abs_le.mp (G.move 13 2 8 4 (by decide) (by decide))).2
  have h23 := (abs_le.mp (G.move 23 2 24 2 (by decide) (by decide))).1
  have h24 := (abs_le.mp (G.move 25 2 14 4 (by decide) (by decide))).1
  have h25 := (abs_le.mp (G.move 25 2 2 6 (by decide) (by decide))).1
  have h26 := (abs_le.mp (G.move 7 3 8 3 (by decide) (by decide))).1
  have h27 := (abs_le.mp (G.move 19 3 2 6 (by decide) (by decide))).1
  have h28 := (abs_le.mp (G.move 20 3 13 4 (by decide) (by decide))).1
  have h29 := (abs_le.mp (G.move 0 4 2 4 (by decide) (by decide))).2
  have h30 := (abs_le.mp (G.move 1 4 2 4 (by decide) (by decide))).2
  have h31 := (abs_le.mp (G.move 1 4 2 5 (by decide) (by decide))).2
  have h32 := (abs_le.mp (G.move 3 4 0 6 (by decide) (by decide))).2
  have h33 := (abs_le.mp (G.move 13 4 14 4 (by decide) (by decide))).1
  have h34 := (abs_le.mp (G.move 0 5 1 5 (by decide) (by decide))).2
  have h35 := (abs_le.mp (G.move 0 5 2 5 (by decide) (by decide))).2
  have h36 := (abs_le.mp (G.move 1 5 2 6 (by decide) (by decide))).2
  have h37 := G.last 4 (by decide)
  have h38 := G.last 6 (by decide)
  norm_num [gridDiff, gridMean, gridA, harmonicSum, Finset.sum_range_succ, Nat.choose, G.peak, G.zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38
  have h : 58649705902008249183185762979018640834012454863311001105*d ≤ 0 := by
    linear_combination 493095757965014457703886739091519408307014276761726567942*h0 + 59743898275216172536455969430976904308272297247178404676*h1 + 12680523516918575838343141024342707875228003326914367026*h2 + 18887192432187749522383303839392795981510762629200128850*h3 +
      19274208917237529400721998436365876209560350722030454692*h4 + 7850183173273637273144441853514278038332282539416318850*h5 + 54178356116863865599359843281988080338678129933504912680*h6 + 1282517170758542647463542832276589011688238310692520770*h7 +
      552125945684099573402099473725523112406930267201494943*h8 + 7931005195358895340702771218519349651304477926264964202*h9 + 78242449033196880462567803020714770748736684923875990600*h10 + 52582329899435101644010858847665317448168966001910196740*h11 +
      4859075029643331824407894262850331087136106019434741464*h12 + 107444320278960562011687174403981601537689549696886235*h13 + 194597893525782577435850785192715674222753211067351507*h14 + 332244669069778440860679810125429429118975342823399197*h15 +
      16938635451144485743170530463925005093497742852983430985*h16 + 86780477471367577490562499296843878797080750145214831643*h17 + 52806907681357615573864265760633385044441737495859969*h18 + 3391942643264758448048519178263438891495464711721636070*h19 +
      1431977826357479061149715023959356769121333464263181380*h20 + 200074637848774194458284874704515692612002248665093479*h21 + 644446475296870431211270030942287745586683552072696795*h22 + 234192608743506958142744835037837337944291549218205927*h23 +
      315318998439279951237334667890166363948127290058820323*h24 + 2131563246687299680893313965755255965586664603987514717*h25 + 2012296305081770863460632094694759441163278364853325757*h26 + 1924708498493996697204805842942299014980821164844411126*h27 +
      379041796832429941414529759243147407701594202177281015*h28 + 7219688098631577351222921904257310110642466063617908336*h29 + 7376545333017789344434611365908919064255015726303070676*h30 + 3292267497608651669970114225864699250362964412199422564*h31 +
      1721655123740601402062765882604507463014737562137878686*h32 + 514384513638029237827854302296428574055664429647088907*h33 + 446033840855047995689123653686208504088037707611979967*h34 + 299105110868630972538422767910521739650166013317151874*h35 +
      24786429488755487852212367595056652574923347762299763425*h36 + 54745141795715133694872941592669562115328104045815346100*h37 + 31321350832599436557876663232837093308432959197249956900*h38
  linarith only [h, G.pos]

theorem excludesPeak_six : ExcludesPeak 6 := by
  intro f x H
  have hp := H.pos (by decide)
  have hu := H.loc.2
  norm_num at hu
  have hx : x ≤ 1 := by
    by_contra! h
    have hh := interior6 (H.window (N := 6) (k := 3) (a := x-1) (d := 1/3)
      (by decide) (by norm_num) (by linarith) (by norm_num) (by norm_num; linarith))
    norm_num at hh
  have hd : 0 < x/2 := by positivity
  have hk : (↑(2:ℕ):ℝ)*(x/2) = x := by norm_num; ring
  have h₁ := first6 (H.grid (N := 12) (by decide) hd hx hk (by norm_num; linarith))
  have h₂ := second6 (H.grid (N := 24) (by decide) hd hx hk (by norm_num; linarith))
  exact endPt6 (H.grid (N := 38) (by decide) hd hx hk (by simpa using h₂))

theorem order_six : IsLeast {K : ℝ≥0∞ | IsMeanBound 6 K} 1 :=
  exact_of_excludesPeak (by decide) excludesPeak_six

end Whitney.Kryakin
