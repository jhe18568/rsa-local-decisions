import SoftShelteringPoissonRain.DiskDecision.Annuli

/-! # Short components from a hard core and a local clearance ceiling -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def safe (S : Finset Point) (c : ℝ) := {y | ∀ a ∈ S, c ≤ euclid y a}

def piece (S : Finset Point) (c : ℝ) (x : Point) := connectedComponentIn (safe S c) x

def hard (S : Finset Point) := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ euclid a b

def ceilingAt (S : Finset Point) (c : ℝ) (x : Point) (h : ℝ) :=
  ∀ y ∈ piece S c x, euclid y x ≤ 1 → ∃ a ∈ S, euclid y a ≤ 1+h

def spanBound (N : ℕ) := ((2*N*N : ℕ):ℝ)*51

variable {S : Finset Point} {x y a : Point} {h c : ℝ} {N : ℕ}

theorem in_safe (hy : y ∈ piece S c x) : y ∈ safe S c :=
  connectedComponentIn_subset _ _ hy

theorem extend (hy : y ∈ piece S c x) {v : Point} {t : ℝ} (ht : 0 ≤ t)
    (hv : ∀ u ∈ Icc (0:ℝ) t, y+u • v ∈ safe S c) :
    y+t • v ∈ piece S c x := by
  have hp : Continuous (fun u : ℝ => y + u • v) := by fun_prop
  have hc := isPreconnected_Icc.image (fun u : ℝ => y+u • v)
    (hp.continuousOn (s := Icc (0:ℝ) t))
  rw [piece,connectedComponentIn_eq hy]
  apply hc.subset_connectedComponentIn
    (show y ∈ (fun u : ℝ => y + u • v) '' Icc 0 t from ⟨0,⟨le_rfl,ht⟩,by simp⟩)
    (image_subset_iff.mpr (show Icc 0 t ⊆ (fun u : ℝ => y+u • v) ⁻¹' safe S c from
      fun _ h => hv _ h))
  exact ⟨t,⟨ht,le_rfl⟩,rfl⟩

theorem two_rings (hc : 1 < c) (hh : h ∈ Ioc (0:ℝ) (1/4))
    (hu : ceilingAt S c x h) (hy : y ∈ piece S c x) (he : euclid y x ≤ 1/2) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ y ∈ ringAt a h ∧ y ∈ ringAt b h := by
  obtain ⟨a,ha,hd⟩ := hu y hy (by linarith)
  have hca := in_safe hy a ha
  have h₀ := hh.1
  have h₁ := hh.2
  by_contra! hn
  have ho (b) (hb : b ∈ S) (hba : a ≠ b) : 1+5*h < euclid y b := by
    exact lt_of_not_ge fun hl => hn a ha b hb hba
      ⟨hc.le.trans hca,by linarith⟩ ⟨hc.le.trans (in_safe hy b hb),hl⟩
  let f := fun t : ℝ => y+t • (y-a)
  have hlen (t : ℝ) (ht : t ∈ Icc (0:ℝ) h) : euclid (f t) y ≤ 2*h := by
    rw [show f t = _ from rfl,move_dist _ _ ht.1,len_sub]
    nlinarith [ht.1,ht.2]
  have hfar (t : ℝ) (ht : t ∈ Icc (0:ℝ) h) (b) (hb : b ∈ S) (hba : a ≠ b) :
      1+h < euclid (f t) b := by
    have he' := euclid_tri y (f t) b
    rw [euclid_sym y (f t)] at he'
    linarith [ho b hb hba,hlen t ht]
  have heq (t : ℝ) (ht : 0 ≤ t) : euclid (f t) a = (1+t)*euclid y a := by
    rw [← len_sub,show f t - a = (1+t) • (y-a) by
      simp only [f,add_smul,one_smul]; abel,len_smul,abs_of_nonneg (by linarith),len_sub]
  have hm : f h ∈ piece S c x := by
    apply extend hy h₀.le
    intro t ht b hb
    change c ≤ euclid (f t) b
    by_cases he : a = b
    · rw [← he,heq t ht.1]
      nlinarith [ht.1]
    · linarith [hfar t ht b hb he]
  obtain ⟨b,hb,hb'⟩ := hu _ hm ((euclid_tri _ y _).trans (by
    linarith [hlen h ⟨h₀.le,le_rfl⟩]))
  by_cases he : a = b
  · rw [← he,heq h h₀.le] at hb'
    nlinarith
  · exact (hfar _ ⟨h₀.le,le_rfl⟩ b hb he).not_ge hb'

theorem piece_radius (hc : 1 < c) (hx : x ∈ safe S c) (hd : hard S)
    (hn : S.card ≤ N) (hh : h ∈ Ioc (0:ℝ) (1/4))
    (hu : ceilingAt S c x h) (hs : spanBound N * √h ≤ 1/2)
    (hy : y ∈ piece S c x) : euclid y x ≤ spanBound N * √h := by
  by_contra! he
  let I := Fin (2*N*N+1)
  let r := fun i : I => (i.val:ℝ)*51*√h
  have hq (i : I) : r i ≤ spanBound N * √h :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) (by norm_num)) (sqrt_nonneg _)
  have hi (i : I) : ∃ p ∈ piece S c x, euclid p x = r i := by
    apply isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn hx) hy (euclid_cont x).continuousOn
    rw [zero_dist]
    exact ⟨by unfold r; positivity,(hq i).trans he.le⟩
  choose p hp hr using hi
  have hpair (i : I) : ∃ a b : ↥S, a.val ≠ b.val ∧
      p i ∈ ringAt a.val h ∧ p i ∈ ringAt b.val h := by
    obtain ⟨a,ha,b,hb,h⟩ := two_rings hc hh hu (hp i) ((hr i).trans_le ((hq i).trans hs))
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,h⟩
  choose a b hab ha hb using hpair
  let f := fun i : I => (a i,b i,side (a i) (b i) (p i))
  have hcard : Fintype.card (↥S × ↥S × Bool) < Fintype.card I := by
    simp only [I,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Fintype.card_fin]
    have hm := Nat.mul_le_mul hn hn
    nlinarith
  obtain ⟨i,j,hij,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  simp only [f,Prod.mk.injEq] at hf
  have hs' := hf.2.2
  rw [← hf.1,← hf.2.1] at hs'
  have hle := lens_diameter ⟨hh.1.le,by linarith [hh.2]⟩
    (hd _ (b i).2 _ (a i).2 (hab i).symm) (ha i) (hb i)
    (show p j ∈ ringAt (a i) h by rw [hf.1]; exact ha j)
    (show p j ∈ ringAt (b i) h by rw [hf.2.1]; exact hb j) hs'
  have hsep (i j : I) (hij : i < j) : r i + 50*√h < r j := by
    have hn' : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    unfold r
    nlinarith [sqrt_pos.mpr hh.1]
  rcases lt_or_gt_of_ne hij with hg|hg
  · linarith only [hsep i j hg,hr i,hr j,hle,euclid_tri (p j) (p i) x,euclid_sym (p i) (p j)]
  · linarith only [hsep j i hg,hr i,hr j,hle,euclid_tri (p i) (p j) x]

end RsaFormal.ForceFront.DiskDecision
