import WhitneyLean
import Kryakin.Grid

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! Theorem 1 in order 5. Each integer combination is checked over the reals. -/

set_option maxHeartbeats 3200000 in
theorem interior5 {X Y : ℕ → ℝ} {d : ℝ} (G : Window 5 2 5 d X Y) :
    10*d < 5 := by
  have h0 := (abs_le.mp (G.box 0 (by decide))).2
  have h1 := (abs_le.mp (G.box 1 (by decide))).1
  have h2 := (abs_le.mp (G.box 2 (by decide))).1
  have h3 := (abs_le.mp (G.box 3 (by decide))).2
  have h4 := (abs_le.mp (G.box 4 (by decide))).1
  have h5 := (abs_le.mp (G.box 5 (by decide))).2
  have h6 := (abs_le.mp (G.move 2 0 0 1 (by decide) (by decide))).2
  norm_num [gridDiff, gridMean, Finset.sum_range_succ, Nat.choose, G.peak] at h6
  have h : 54*d ≤ 130*(4/25) := by
    linear_combination 3*h0 + 30*h1 + 20*h2 + 60*h3 +
      15*h4 + 2*h5 + 6*h6
  linarith only [h]

set_option maxHeartbeats 3200000 in
theorem first5 {X Y : ℕ → ℝ} {d : ℝ} (G : Grid 5 2 10 d X Y) :
    20*d ≤ 5 := by
  have h0 := (abs_le.mp (G.box 1 (by decide))).1
  have h1 := (abs_le.mp (G.box 3 (by decide))).2
  have h2 := (abs_le.mp (G.box 6 (by decide))).1
  have h3 := (abs_le.mp (G.box 8 (by decide))).2
  have h4 := (abs_le.mp (G.box 10 (by decide))).1
  have h5 := (abs_le.mp (G.move 0 1 1 1 (by decide) (by decide))).2
  have h6 := (abs_le.mp (G.move 2 1 3 1 (by decide) (by decide))).1
  have h7 := (abs_le.mp (G.move 3 1 4 1 (by decide) (by decide))).1
  have h8 := (abs_le.mp (G.move 4 1 5 1 (by decide) (by decide))).1
  have h9 := (abs_le.mp (G.move 2 0 0 1 (by decide) (by decide))).2
  have h10 := (abs_le.mp (G.move 1 1 0 2 (by decide) (by decide))).1
  norm_num [gridDiff, gridMean, Finset.sum_range_succ, Nat.choose, G.peak, G.zero] at h5 h6 h7 h8 h9 h10
  have h : 26131*d ≤ 37944*(4/25) := by
    linear_combination 19200*h0 + 17664*h1 + 840*h2 + 216*h3 +
      24*h4 + 687*h5 + 245*h6 + 126*h7 +
      21*h8 + 3018*h9 + 12*h10
  linarith only [h]

set_option maxHeartbeats 3200000 in
theorem second5 {X Y : ℕ → ℝ} {d : ℝ} (G : Grid 5 2 20 d X Y) :
    27*d ≤ 5 := by
  have h0 := (abs_le.mp (G.box 1 (by decide))).1
  have h1 := (abs_le.mp (G.box 5 (by decide))).2
  have h2 := (abs_le.mp (G.box 12 (by decide))).1
  have h3 := (abs_le.mp (G.box 17 (by decide))).2
  have h4 := (abs_le.mp (G.box 20 (by decide))).1
  have h5 := (abs_le.mp (G.move 0 1 1 1 (by decide) (by decide))).1
  have h6 := (abs_le.mp (G.move 5 1 6 1 (by decide) (by decide))).1
  have h7 := (abs_le.mp (G.move 6 1 7 1 (by decide) (by decide))).2
  have h8 := (abs_le.mp (G.move 13 1 14 1 (by decide) (by decide))).1
  have h9 := (abs_le.mp (G.move 14 1 15 1 (by decide) (by decide))).1
  have h10 := (abs_le.mp (G.move 0 2 1 2 (by decide) (by decide))).1
  have h11 := (abs_le.mp (G.move 1 2 2 2 (by decide) (by decide))).1
  have h12 := (abs_le.mp (G.move 4 2 5 2 (by decide) (by decide))).2
  have h13 := (abs_le.mp (G.move 5 2 6 2 (by decide) (by decide))).1
  have h14 := (abs_le.mp (G.move 8 2 9 2 (by decide) (by decide))).2
  have h15 := (abs_le.mp (G.move 9 2 10 2 (by decide) (by decide))).1
  have h16 := (abs_le.mp (G.move 0 3 1 3 (by decide) (by decide))).1
  have h17 := (abs_le.mp (G.move 3 3 4 3 (by decide) (by decide))).1
  have h18 := (abs_le.mp (G.move 4 3 5 3 (by decide) (by decide))).1
  have h19 := (abs_le.mp (G.move 2 0 0 1 (by decide) (by decide))).2
  have h20 := (abs_le.mp (G.move 1 1 0 2 (by decide) (by decide))).1
  norm_num [gridDiff, gridMean, Finset.sum_range_succ, Nat.choose, G.peak, G.zero] at h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have h : 2753329455923*d ≤ 1758756694200*(4/25) := by
    linear_combination 284631637500*h0 + 1158285106000*h1 + 193657944600*h2 + 94351357100*h3 +
      27830649000*h4 + 37479132762*h5 + 11543152977*h6 + 76278728790*h7 +
      5422226175*h8 + 10741450405*h9 + 255799605873*h10 + 106744098765*h11 +
      43600782570*h12 + 4419914235*h13 + 3928960600*h14 + 10494544835*h15 +
      224852116290*h16 + 80044635450*h17 + 6594653760*h18 + 247066541010*h19 +
      351918647580*h20
  linarith only [h]

set_option maxHeartbeats 3200000 in
theorem endPt5 {X Y : ℕ → ℝ} {d : ℝ} (G : Grid 5 2 27 d X Y) :
    False := by
  have h0 := (abs_le.mp (G.inc 3 (by decide))).2
  have h1 := (abs_le.mp (G.inc 13 (by decide))).1
  have h2 := (abs_le.mp (G.inc 21 (by decide))).2
  have h3 := (abs_le.mp (G.inc 22 (by decide))).2
  have h4 := (abs_le.mp (G.inc 26 (by decide))).1
  have h5 := (abs_le.mp (G.move 2 0 0 1 (by decide) (by decide))).2
  have h6 := (abs_le.mp (G.move 26 0 17 2 (by decide) (by decide))).1
  have h7 := (abs_le.mp (G.move 0 1 1 1 (by decide) (by decide))).1
  have h8 := (abs_le.mp (G.move 1 1 0 2 (by decide) (by decide))).1
  have h9 := (abs_le.mp (G.move 14 1 15 1 (by decide) (by decide))).1
  have h10 := (abs_le.mp (G.move 16 1 11 3 (by decide) (by decide))).2
  have h11 := (abs_le.mp (G.move 21 1 12 3 (by decide) (by decide))).1
  have h12 := (abs_le.mp (G.move 0 2 1 2 (by decide) (by decide))).1
  have h13 := (abs_le.mp (G.move 0 2 1 3 (by decide) (by decide))).1
  have h14 := (abs_le.mp (G.move 3 2 4 2 (by decide) (by decide))).2
  have h15 := (abs_le.mp (G.move 4 2 1 4 (by decide) (by decide))).2
  have h16 := (abs_le.mp (G.move 16 2 2 5 (by decide) (by decide))).1
  have h17 := (abs_le.mp (G.move 1 3 2 5 (by decide) (by decide))).2
  have h18 := (abs_le.mp (G.move 2 3 1 5 (by decide) (by decide))).2
  have h19 := (abs_le.mp (G.move 8 3 1 5 (by decide) (by decide))).2
  have h20 := (abs_le.mp (G.move 11 3 2 5 (by decide) (by decide))).1
  have h21 := (abs_le.mp (G.move 0 4 2 4 (by decide) (by decide))).2
  have h22 := (abs_le.mp (G.move 1 4 2 4 (by decide) (by decide))).2
  have h23 := (abs_le.mp (G.move 1 4 2 5 (by decide) (by decide))).2
  have h24 := (abs_le.mp (G.move 0 5 1 5 (by decide) (by decide))).2
  have h25 := (abs_le.mp (G.move 1 5 2 5 (by decide) (by decide))).2
  have h26 := G.last 4 (by decide)
  have h27 := G.last 5 (by decide)
  norm_num [gridDiff, gridMean, gridA, harmonicSum, Finset.sum_range_succ, Nat.choose, G.peak, G.zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
  have h : 260620005921741769139075918052668*d ≤ 0 := by
    linear_combination 2407105258240236995195612441049228*h0 + 270823764790968067702773217387283*h1 + 61984606161543568765968666557067*h2 + 86101819383717694302754828988870*h3 +
      53981789835691785528978391941122*h4 + 352340945928241467755585465447760*h5 + 4297712317204046372712867765720*h6 + 40456467394242012248470309773500*h7 +
      589858537035416887012575901829520*h8 + 1798643422797448208102773650950*h9 + 1386165504907329380055440459550*h10 + 4578963289214229145477739743020*h11 +
      182033951082610470326171330722680*h12 + 463733225913811462738408126185000*h13 + 69111060359729304035742380911772*h14 + 69322999025341005232639174490700*h15 +
      15263210964047430484925799143400*h16 + 126853247122562634706377825369120*h17 + 42463799383995826515484891793205*h18 + 5776448931828019948555276241010*h19 +
      13370788780012794077140123292670*h20 + 49593048397732076273598100603400*h21 + 27888384612752339884561090433942*h22 + 58586097693038202662204398821570*h23 +
      1406254860050913863824359886500*h24 + 5022063959576874520663403797933*h25 + 256289280154425176068582044616800*h26 + 213948207175374742083480521338800*h27
  linarith only [h, G.pos]

theorem excludesPeak_five : ExcludesPeak 5 := by
  intro f x H
  have hp := H.pos (by decide)
  have hu := H.loc.2
  norm_num at hu
  have hx : x ≤ 1 := by
    by_contra! h
    have hh := interior5 (H.window (N := 5) (k := 2) (a := x-1) (d := 1/2)
      (by decide) (by norm_num) (by linarith) (by norm_num) (by norm_num; linarith))
    norm_num at hh
  have hd : 0 < x/2 := by positivity
  have hk : (↑(2:ℕ):ℝ)*(x/2) = x := by norm_num; ring
  have h₁ := first5 (H.grid (N := 10) (by decide) hd hx hk (by norm_num; linarith))
  have h₂ := second5 (H.grid (N := 20) (by decide) hd hx hk (by norm_num; linarith))
  exact endPt5 (H.grid (N := 27) (by decide) hd hx hk (by simpa using h₂))

theorem order_five : IsLeast {K : ℝ≥0∞ | IsMeanBound 5 K} 1 :=
  exact_of_excludesPeak (by decide) excludesPeak_five

end Whitney.Kryakin
