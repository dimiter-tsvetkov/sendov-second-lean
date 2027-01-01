import WhitneyLean.Contacts

/-!
# The third Whitney constant is at most `239 / 360`

The values of the normalized function at `p, 2p, 4p, …` lie below a parabola
(`dyadic_chord`). This bounds them all by the last one.
The normalization on [0,3] makes the error in the doubling relation equal to three.
-/
open scoped ENNReal
namespace Whitney.Chord

set_option maxHeartbeats 1600000

structure Bounds (u : ℝ → ℝ) : Prop where
  low : ∀ t, 0 ≤ t → t ≤ 3 → 0 ≤ u t
  high : ∀ t, 0 ≤ t → t ≤ 3 → u t ≤ 239
  step : ∀ a b c d, 0 ≤ a → a ≤ 3 → 0 ≤ d → d ≤ 3 →
    b - a = c - b → c - b = d - c → u a - 3*u b + 3*u c - u d ≤ 180
  start : u 0 = 239
  finish : u 3 = 0

variable {u : ℝ → ℝ} {p q t x : ℝ}

theorem Bounds.reflect (H : Bounds u) : Bounds (fun t => 239 - u (3-t)) where
  low t h k := by linarith [H.high (3-t) (by linarith) (by linarith)]
  high t h k := by linarith [H.low (3-t) (by linarith) (by linarith)]
  step a b c d ha ka hd kd h k := by
    linarith [H.step (3-d) (3-c) (3-b) (3-a) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)]
  start := by simp [H.finish]
  finish := by simp [H.start]

theorem Bounds.zeroStep (H : Bounds u) (t : ℝ) (ht : 0 ≤ t) (kt : t ≤ 1) :
    59 + 3*u (2*t) - 3*u t ≤ u (3*t) ∧ u (2*t) ≤ u t + 60 := by
  have a := H.step 0 t (2*t) (3*t) le_rfl (by norm_num) (by linarith) (by linarith)
    (by ring) (by ring)
  constructor <;> linarith [H.start, H.high (3*t) (by linarith) (by linarith)]

theorem Bounds.doubling (H : Bounds u) (t : ℝ) (ht : 0 ≤ t) (kt : 4*t ≤ 3) :
    6*u (2*t) - 8*u t - u (4*t) ≤ 3 := by
  linarith [(H.zeroStep t ht (by linarith)).1,
    H.step t (2*t) (3*t) (4*t) ht (by linarith) (by linarith) kt (by ring) (by ring)]

/-- Nondecreasing slopes for the ordinates (u(t) + 1)/t at t, 2t, 4t. -/
theorem Bounds.convex (H : Bounds u) (t : ℝ) (ht : 0 < t) (kt : 4*t ≤ 3) :
    2 * ((u (2*t)+1)/(2*t) - (u t+1)/t) ≤
      (u (4*t)+1)/(4*t) - (u (2*t)+1)/(2*t) := by
  field_simp
  rw [show t*4 = 4*t by ring]
  linarith [H.doubling t ht.le kt]

/-- After subtracting the chord and rescaling, a positive ordinate would force
all subsequent ordinates to be positive, including the last one. -/
private theorem max_principle (g : ℕ → ℝ) (k : ℕ) (g0 : g 0 = 0) (gk : g k = 0)
    (step : ∀ i : ℕ, i+2 ≤ k → 6*g (i+1)-8*g i ≤ g (i+2))
    {j : ℕ} (hj : j ≤ k) : g j ≤ 0 := by
  have grow (i : ℕ) (hi : i+1 ≤ k) (pos : 0 < g i) : 4*g i ≤ g (i+1) := by
    induction i with
    | zero => linarith
    | succ i ih =>
      have s := step i hi
      by_cases h : 0 < g i
      · linarith [ih (by omega) h]
      · linarith
  by_contra! h
  have pos (i : ℕ) (ji : j ≤ i) (ik : i ≤ k) : 0 < g i := by
    induction i, ji using Nat.le_induction with
    | base => exact h
    | succ i _ ih => linarith [ih (by omega), grow i ik (ih (by omega))]
  linarith [pos k hj le_rfl]

/-- The chord estimate (3) at any dyadic node, with no change of constants. -/
theorem dyadic_chord (d : ℕ → ℝ) (k : ℕ) (hk : 0 < k) (d0 : d 0 = 0)
    (step : ∀ i : ℕ, i+2 ≤ k → 6*d (i+1)-8*d i-d (i+2) ≤ 3)
    {j : ℕ} (hj : j ≤ k) :
    d j ≤ ((2:ℝ)^j-1)*(2^k-2^j)/2^k +
      (2^j*(2^j-1))/(2^k*(2^k-1))*d k := by
  let N := (2:ℝ)^k
  have hN : 1 < N := one_lt_pow₀ (by norm_num) hk.ne'
  have hn : 0 < N := by linarith
  have hh : 0 < N-1 := by linarith
  let g : ℕ → ℝ := fun i =>
    N*(N-1)*d i - (N-1)*(2^i-1)*(N-2^i) - 2^i*(2^i-1)*d k
  have g0 : g 0 = 0 := by simp [g,d0]
  have gk : g k = 0 := by simp [g,N]
  have gs (i : ℕ) (h : i+2 ≤ k) : 6*g (i+1)-8*g i ≤ g (i+2) := by
    have z := mul_le_mul_of_nonneg_left (step i h) (mul_pos hn hh).le
    dsimp [g]
    simp only [pow_succ]
    linarith only [z]
  have z := max_principle g k g0 gk gs hj
  dsimp [g] at z
  change d j ≤ ((2:ℝ)^j-1)*(N-2^j)/N + 2^j*(2^j-1)/(N*(N-1))*d k
  field_simp
  linarith only [z]

theorem Bounds.chord (H : Bounds u) (hp : 0 < p) (e : u p = 0)
    {k j : ℕ} (hk : 0 < k) (h : 2^k*p ≤ 3) (hj : j ≤ k) :
    u (2^j*p) ≤ ((2:ℝ)^j-1)*(2^k-2^j)/2^k +
      (2^j*(2^j-1))/(2^k*(2^k-1))*u (2^k*p) := by
  apply dyadic_chord (fun i => u (2^i*p)) k hk (by simpa using e) _ hj
  intro i hi
  have a : 4*(2^i*p) ≤ 3 := by
    rw [show (4:ℝ)*(2^i*p) = 2^(i+2)*p by ring]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) hp.le).trans h
  have z := H.doubling (2^i*p) (by positivity) a
  rw [show 2*(2^i*p) = 2^(i+1)*p by ring, show 4*(2^i*p) = 2^(i+2)*p by ring] at z
  exact z

/-- The four internal nodes on the chord from 1 to 32. -/
theorem Bounds.chord32 (H : Bounds u) (hp : 0 < p) (e : u p = 0) (k : 16*p ≤ 1) :
    u (2*p) ≤ 15/16 + u (32*p)/496 ∧ u (4*p) ≤ 21/8 + 3*u (32*p)/248 ∧
    u (8*p) ≤ 21/4 + 7*u (32*p)/124 ∧ u (16*p) ≤ 15/2 + 15*u (32*p)/62 := by
  have B (j : ℕ) (hj : j ≤ 5) := H.chord hp e (k := 5) (j := j) (by decide) (by norm_num; linarith) hj
  have a := B (j := 1) (by decide)
  have b := B (j := 2) (by decide)
  have c := B (j := 3) (by decide)
  have d := B (j := 4) (by decide)
  norm_num at a b c d
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Only chords with right endpoint 2, 4, 8, 16 are needed here. -/
theorem Bounds.firstFour (H : Bounds u) (hp : 0 < p) (e : u p = 0)
    (hx : x = p ∨ x = 2*p ∨ x = 4*p ∨ x = 8*p) (kx : x ≤ 1) :
    30*u x ≤ 7*u (2*x) + 105 := by
  have w : 0 ≤ u (2*x) :=
    H.low (2*x) (by rcases hx with rfl|rfl|rfl|rfl <;> linarith) (by linarith)
  rcases hx with rfl|rfl|rfl|rfl
  · linarith
  · have z := H.chord hp e (j := 1) (k := 2) (by decide) (by norm_num; linarith) (by decide)
    norm_num at z
    rw [show 2*(2*p) = 4*p by ring] at w ⊢
    linarith
  · have z := H.chord hp e (j := 2) (k := 3) (by decide) (by norm_num; linarith) (by decide)
    norm_num at z
    rw [show 2*(4*p) = 8*p by ring] at w ⊢
    linarith
  · have z := H.chord hp e (j := 3) (k := 4) (by decide) (by norm_num; linarith) (by decide)
    norm_num at z
    rw [show 2*(8*p) = 16*p by ring] at w ⊢
    linarith

/-- The extra mesh starts at p/3. Four differences control its third value. -/
theorem Bounds.thirds (H : Bounds u) (hp : 0 < p) (e : u p = 0) (k : 16*p ≤ 1) :
    9*u (4*p/3) ≤ 481 + 2*u (2*p) := by
  have a := H.step (4*p/3) p (2*p/3) (p/3) (by linarith) (by linarith)
    (by linarith) (by linarith) (by ring) (by ring)
  have b := H.step (2*p/3) p (4*p/3) (5*p/3) (by linarith) (by linarith)
    (by linarith) (by linarith) (by ring) (by ring)
  have c := H.step (p/3) p (5*p/3) (7*p/3) (by linarith) (by linarith)
    (by linarith) (by linarith) (by ring) (by ring)
  have d := H.step (7*p/3) (2*p) (5*p/3) (4*p/3) (by linarith) (by linarith)
    (by linarith) (by linarith) (by ring) (by ring)
  have f := H.step 0 (2*p/3) (4*p/3) (2*p) le_rfl (by norm_num)
    (by linarith) (by linarith) (by ring) (by ring)
  linarith [H.start]

theorem Bounds.small (H : Bounds u) (hp : 0 < p) (e : u p = 0) (k : 16*p ≤ 1) :
    1 < 32*p ∧ u (32*p) < 90 ∧ u (32*p/3) < 10 ∧ u (64*p/3) < 20 := by
  obtain ⟨i,j,l,n⟩ := H.chord32 hp e k
  have w : u (32*p) < 90 := by
    have z := (H.zeroStep (16*p) (by linarith) k).2
    rw [show 2*(16*p) = 32*p by ring] at z
    linarith
  have f := H.step 0 (4*p/3) (8*p/3) (4*p) le_rfl (by norm_num)
    (by linarith) (by linarith) (by ring) (by ring)
  have g := H.step 0 (8*p/3) (16*p/3) (8*p) le_rfl (by norm_num)
    (by linarith) (by linarith) (by ring) (by ring)
  have h := H.step 0 (16*p/3) (32*p/3) (16*p) le_rfl (by norm_num)
    (by linarith) (by linarith) (by ring) (by ring)
  have m := H.step 0 (32*p/3) (64*p/3) (32*p) le_rfl (by norm_num)
    (by linarith) (by linarith) (by ring) (by ring)
  have y : 9*u (32*p/3) ≤ -2 + 29*u (32*p)/31 := by
    linarith only [i,j,l,n,f,g,h,H.start,H.thirds hp e k]
  have z : 9*u (64*p/3) ≤ -179 + 122*u (32*p)/31 := by linarith only [y,m,H.start]
  refine ⟨?_,w,by linarith only [y,w],by linarith only [z,w]⟩
  by_contra! h32
  have s := H.chord hp e (j := 5) (k := 6) (by decide) (by norm_num; linarith) (by decide)
  norm_num at s
  have step := (H.zeroStep (32*p) (by linarith) h32).2
  rw [show 2*(32*p) = 64*p by ring] at step
  linarith only [s, z, step,
    H.low (64*p/3) (by linarith) (by linarith)]

private theorem selectFour (h : p ≤ t) (k : t ≤ 16*p) :
    ∃ x, (x = p ∨ x = 2*p ∨ x = 4*p ∨ x = 8*p) ∧ x ≤ t ∧ t ≤ 2*x := by
  by_cases a : t ≤ 2*p
  · exact ⟨p, Or.inl rfl, h, a⟩
  by_cases b : t ≤ 4*p
  · exact ⟨2*p, Or.inr (Or.inl rfl), by linarith, by linarith⟩
  by_cases c : t ≤ 8*p
  · exact ⟨4*p, Or.inr (Or.inr (Or.inl rfl)), by linarith, by linarith⟩
  exact ⟨8*p, Or.inr (Or.inr (Or.inr rfl)), by linarith, by linarith⟩

/-- Locate the second intermediate contact before choosing an orientation. -/
theorem Bounds.locate (H : Bounds u) (hp : 0 < p) (e : u p = 0)
    (pq : p < q) (f : u q = 239) : 2 < q := by
  by_contra! h
  have large (y : ℝ) (hy : q ≤ 2*y) (ky : y ≤ q) : 298 ≤ 3*u y := by
    have d := H.step (2*y-q) y q (2*q-y) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring) (by ring)
    linarith [H.low (2*y-q) (by linarith) (by linarith),
      H.high (2*q-y) (by linarith) (by linarith)]
  by_cases a : q ≤ 2*p
  · linarith [large p a pq.le]
  by_cases b : q/2 ≤ 16*p
  · obtain ⟨x,hx,xt,tx⟩ := selectFour (by linarith : p ≤ q/2) b
    have xp : 0 ≤ x := by linarith
    linarith [large (2*x) (by linarith) (by linarith), H.firstFour hp e hx (by linarith),
      (H.zeroStep x xp (by linarith)).2]
  · obtain ⟨k,w,_⟩ := H.small hp e (by linarith)
    linarith [large (32*p) (by linarith) (by linarith)]

/-- Use x and 1 as the middle terms of a progression. -/
theorem Bounds.middle (H : Bounds u) (h : 388/3 ≤ u 1) (a : 1/2 ≤ x) (b : x ≤ 1) :
    208 ≤ 3*u x + u (2-x) := by
  have d := H.step (2*x-1) x 1 (2-x) (by linarith) (by linarith)
    (by linarith) (by linarith) (by ring) (by ring)
  linarith [H.low (2*x-1) (by linarith) (by linarith)]

theorem Bounds.left (H : Bounds u) (h : 388/3 ≤ u 1) (a : 1/2 ≤ x) (b : x ≤ 2/3) :
    913 ≤ 27*u x + 12*u (2*x) ∧ 8*u (2*x) ≤ 183 + 12*u x := by
  constructor
  · have c := H.step (5*x-2) (2*x) (2-x) (4-4*x) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring) (by ring)
    have d := H.step (8*x-4) (2*x) (4-4*x) (8-10*x) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring) (by ring)
    linarith [H.middle h a (by linarith), H.low (5*x-2) (by linarith) (by linarith),
      H.low (8*x-4) (by linarith) (by linarith), H.high (8-10*x) (by linarith) (by linarith)]
  · have c := H.step (x/2) x (3*x/2) (2*x) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring) (by ring)
    have d := (H.zeroStep (3*x/2) (by linarith) (by linarith)).2
    rw [show 2*(3*x/2) = 3*x by ring] at d
    linarith [H.low (x/2) (by linarith) (by linarith), (H.zeroStep x (by linarith) (by linarith)).1]

theorem Bounds.right (H : Bounds u) (h : 388/3 ≤ u 1) (a : 2/3 ≤ x) (b : x ≤ 1) :
    20 < u x ∧ 643 ≤ 39*u x - 3*u (2*x) := by
  have c := H.step (3*x-2) x (2-x) (4-3*x) (by linarith) (by linarith)
    (by linarith) (by linarith) (by ring) (by ring)
  have f := H.step (2*x-1) x 1 (2-x) (by linarith) (by linarith)
    (by linarith) (by linarith) (by ring) (by ring)
  have l : 9*u 1 ≤ 720+12*u x+u (4-3*x) := by
    linarith [H.low (3*x-2) (by linarith) (by linarith), H.low (2*x-1) (by linarith) (by linarith)]
  constructor
  · by_contra! h20
    have link (y : ℝ) (i : x ≤ y) (j : y ≤ 2*x) : u y < 160 := by
      have g := H.step (2*x-y) x y (2*y-x) (by linarith) (by linarith)
        (by linarith) (by linarith) (by ring) (by ring)
      linarith [H.low (2*x-y) (by linarith) (by linarith),
        H.high (2*y-x) (by linarith) (by linarith)]
    by_cases large : 4/5 ≤ x
    · linarith [link (4-3*x) (by linarith) (by linarith)]
    · have d := H.step (7*x/2-2) x (2-3*x/2) (4-4*x) (by linarith) (by linarith)
        (by linarith) (by linarith) (by ring) (by ring)
      have z := (H.zeroStep (2-3*x/2) (by linarith) (by linarith)).2
      rw [show 2*(2-3*x/2) = 4-3*x by ring] at z
      linarith [H.low (7*x/2-2) (by linarith) (by linarith),
        link (4-4*x) (by linarith) (by linarith)]
  · have d := H.step (3*x) 2 (4-3*x) (6-6*x) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring) (by ring)
    have z := H.step 0 1 2 3 le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    linarith [H.start, H.finish, (H.zeroStep x (by linarith) b).1,
      H.high (6-6*x) (by linarith) (by linarith)]

theorem Bounds.exclude (H : Bounds u) (hp : 0 < p) (e : u p = 0)
    (k : p ≤ 1) (h : 388/3 ≤ u 1) : False := by
  by_cases a : 16*p ≤ 1
  · obtain ⟨l,_,i,j⟩ := H.small hp e a
    by_cases b : 1/2 ≤ 32*p/3
    · have f := (H.left h b (by linarith)).1
      rw [show 2*(32*p/3) = 64*p/3 by ring] at f
      linarith
    · linarith [(H.right (x := 64*p/3) h (by linarith) (by linarith)).1]
  · obtain ⟨x,hx,r,s⟩ := selectFour k (by linarith)
    have f := H.firstFour hp e hx r
    rcases le_total x (2/3) with z|z
    · obtain ⟨i,j⟩ := H.left h (by linarith) z
      linarith
    · linarith [(H.right h z r).2, (H.zeroStep x (by linarith) r).2]

theorem no_four_contacts (H : Bounds u) (hp : 0 < p) (pq : p < q) (hq : q < 3)
    (ep : u p = 0) (eq : u q = 239) : False := by
  have b := H.locate hp ep pq eq
  have r : 239-u (3-(3-q)) = 0 := by rw [sub_sub_cancel, eq]; norm_num
  have s : 239-u (3-(3-p)) = 239 := by rw [sub_sub_cancel, ep]; norm_num
  have a := H.reflect.locate (by linarith : 0 < 3-q) r (by linarith : 3-q < 3-p) s
  have z := H.step 0 1 2 3 le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
  by_cases h : 388/3 ≤ u 1
  · exact H.exclude hp ep (by linarith) h
  · refine H.reflect.exclude (by linarith : 0 < 3-q) r (by linarith) ?_
    rw [show (3:ℝ)-1 = 2 by norm_num]
    linarith [H.start, H.finish]

private theorem diff_three (v : ℝ → ℝ) (a b c d : ℝ)
    (h : b-a = c-b) (k : c-b = d-c) :
    diff 3 (b-a) v a = v a - 3*v b + 3*v c - v d := by
  simp only [diff, Finset.sum_range_succ, Finset.sum_range_zero]
  have h1 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num [Nat.choose]
  have h2 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num [Nat.choose]
  rw [h1,h2]
  push_cast
  rw [show a+0*(b-a) = a by ring, show a+1*(b-a) = b by ring,
    show a+2*(b-a) = c by linarith, show a+3*(b-a) = d by linarith]
  simp
  ring

/-- The factor 239/(2A) multiplies the differences by at most 180. -/
theorem profile_bound {v : ℝ → ℝ} {A l s : ℝ} (H : Contacts.Profile v A l s) :
    A < 239/360 := by
  by_contra! h
  let k := 239/(2*A)
  have kp : 0 < k := by unfold k; positivity
  have ka : k*A = 239/2 := by
    unfold k
    have := H.pos
    field_simp
  have kb : k ≤ 180 := (div_le_iff₀ (by linarith : 0 < 2*A)).mpr (by linarith)
  let g : ℝ → ℝ := fun t => 239/2 + k*v (t/3)
  have range (t : ℝ) (ht : 0 ≤ t) (kt : t ≤ 3) : 0 ≤ g t ∧ g t ≤ 239 := by
    have y := abs_le.mp (H.bound (t/3) ⟨by linarith,by linarith⟩)
    dsimp [g]
    constructor <;> linarith [mul_le_mul_of_nonneg_left y.1 kp.le,
      mul_le_mul_of_nonneg_left y.2 kp.le]
  have B : Bounds g := by
    refine ⟨fun t ht kt => (range t ht kt).1, fun t ht kt => (range t ht kt).2,
      ?_, ?_, ?_⟩
    · intro a b c d ha ka' hd kd e f
      have step := H.steps (a/3) (b/3-a/3) (by
        intro j hj
        have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have j3 : (j : ℝ) ≤ 3 := by exact_mod_cast hj
        have r : a/3 + j*(b/3-a/3) = ((3-j)*a+j*d)/9 := by
          rw [show b = (2*a+d)/3 by linarith]
          ring
        rw [r]
        constructor <;> nlinarith)
      rw [diff_three v (a/3) (b/3) (c/3) (d/3) (by linarith) (by linarith)] at step
      dsimp [g]
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp step).2 kp.le,kb]
    · simp [g,H.zero,ka]
    · simp [g,H.last,ka]
  refine no_four_contacts (p := 3*l) (q := 3*(1-s)) B (by linarith [H.left])
    (by linarith [H.middle]) (by linarith [H.right]) ?_ ?_
  · dsimp [g]
    rw [show 3*l/3 = l by ring,H.first,mul_neg,ka]
    ring
  · dsimp [g]
    rw [show 3*(1-s)/3 = 1-s by ring,H.second,ka]
    ring

/-- The unconditional inequality for the Whitney constant on the interval. -/
theorem W_three_le : W 3 ≤ ENNReal.ofReal (239/360) := by
  apply Contacts.transfer (by norm_num)
  exact fun _ _ _ _ _ H => (profile_bound H).le

end Whitney.Chord
