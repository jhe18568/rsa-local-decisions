import SoftShelteringPoissonRain.DiskDecision.Questions

/-! # Transporting a peak from a real prefix to every comparison table through its last anchor -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def before (t : ℝ) (X : Sky) := past t (X ∩ space plane)

def Labels (z : Point) (t : ℝ) (X : Sky) (a : Triple) (Y : Sky) :=
  ∀ i, ∃ q ∈ Y, q ∈ winnersAt (arena z) (before t X) ∧ q.1.2 = a i

def Recordable (z : Point) (t : ℝ) (X Y : Sky) :=
  Y.Finite ∧ Y.Nonempty ∧
  ∀ q ∈ Y, q ∈ winnersAt (arena z) (before t X) ∧ euclid q.1.2 z ≤ 16

variable {t : ℝ} {z p : Point} {r : ℝ} {a : Triple} {w : Weights} {X Y Z : Sky}

theorem Peak.recordable (hp : Peak z (before t X) p r a w) :
    ∃ Y, Recordable z t X Y ∧ Labels z t X a Y := by
  choose q hq he using hp.old
  refine ⟨range q,⟨finite_range _,range_nonempty _,?_⟩,fun i =>
    ⟨_,mem_range_self i,hq i,he i⟩⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨hq i,by rw [he]; linarith [hp.bounded i]⟩

theorem Recordable.union (h : Recordable z t X Y) (h' : Recordable z t X Z) :
    Recordable z t X (Y ∪ Z) :=
  ⟨h.1.union h'.1,h.2.1.mono subset_union_left,
    fun _ hu => hu.elim (h.2.2 _) (h'.2.2 _)⟩

theorem Labels.mono (h : Labels z t X a Y) (hs : Y ⊆ Z) : Labels z t X a Z := by
  intro i
  obtain ⟨q,hq,he⟩ := h i
  exact ⟨q,hs hq,he⟩

theorem Recordable.report {F : Query} (h : Recordable z t X Y)
    (hr : RegularRain (arena z) plane (X ∩ space plane))
    (he : ∀ n (q : RowT n) (y : Fin n), Y ⊆ range q →
      (∀ i, q i ∈ winnersAt (arena z) (before t X)) → coords z q ∈ F n y) :
    ∃ p ∈ Y, (∀ r ∈ Y, r.2 ≤ p.2) ∧ Mention F z X p := by
  obtain ⟨p,hp,ht⟩ := Positive.latest h.1 h.2.1
  have hl (r) (h' : r ∈ Y) : r ∈ observed z X ∧ r.2 < t := by
    have hh := (h.2.2 r h').1
    rw [before,winners_past hr.1] at hh
    exact hh
  refine ⟨p,hp,ht,⟨(hl _ hp).1,(h.2.2 p hp).2,?_⟩⟩
  intro n q y _ hn hu
  refine he n q y (fun r hr' => hu r (hl r hr').1 (h.2.2 r hr').2 (ht _ hr')) ?_
  intro i
  rw [before,winners_past hr.1]
  exact ⟨(hn i).1,(hn i).2.trans_lt (hl p hp).2⟩

variable {n : ℕ} {q : RowT n}

structure Placed (x : Table (Fin n)) (z p : Point) (r : ℝ)
    (a : Triple) (w : Weights) (l : Face (Fin n)) : Prop where
  label : ∀ i, x (l i) = a i-z
  frame : Support (p-z) r (x ∘ l) w
  range : r ∈ Icc (1/2:ℝ) (5/4)
  clear : ∀ i, r ≤ euclid (p-z) (x i)

theorem Peak.place (hp : Peak z (before t X) p r a w) (hy : Labels z t X a Y)
    (hs : Y ⊆ range q) (he : ∀ i, q i ∈ winnersAt (arena z) (before t X)) :
    ∃ l, Placed (coords z q) z p r a w l := by
  have hh (i) : ∃ j, (q j).1.2 = a i := by
    obtain ⟨p,hp,_,he⟩ := hy i
    obtain ⟨j,rfl⟩ := hs hp
    exact ⟨j,he⟩
  choose l hl using hh
  have hm (i) : coords z q (l i) = a i-z := by rw [coords,hl]
  refine ⟨l,hm,?_,⟨by linarith [hp.high],hp.low⟩,?_⟩
  · rw [show coords z q ∘ l = (fun i => a i-z) from funext hm]
    exact hp.toSupport.shift z
  · intro i
    rw [coords,dist_shift]
    exact hp.empty _ ⟨q i,he i,rfl⟩

variable {x : Table (Fin n)} {l : Face (Fin n)} {h u : ℝ}

theorem Placed.locus_mem (hp : Placed x z p r a w l) {R : ℝ} (hc : x ∈ configs R)
    (hs : Spaced x) : x ∈ locus R l univ :=
  locus_iff.mpr ⟨hc,hs,_,_,_,hp.range,hp.frame,fun i _ => hp.clear i⟩

theorem Placed.at_pole (hp : Placed x z p r a w l) : pole l x = p-z :=
  (support_chart hp.frame).2.1

theorem Placed.radius_width (hp : Placed x z p r a w l) (hr : |r-1| ≤ h) :
    |radiusScore l x-1/2| ≤ 2*h := by
  rw [(support_chart hp.frame).2.2]
  exact energy_band hp.range hr

theorem Placed.ground_width (hp : Placed x z p r a w l) (hl : euclid p z ≤ 3)
    (hz : offset z p ≤ u) : |groundScore l x-1/8| ≤ 2*u := by
  rw [groundScore,hp.at_pole,energy_sq,← show ∀ a, len a = euclid a 0 from fun _ => rfl,len_sub,
    show euclid p z^2/2-1/8 = (euclid p z-1/2)*((euclid p z+1/2)/2) by ring,
    abs_mul,abs_of_pos (by linarith [euclid_nn p z] : 0 < (euclid p z+1/2)/2),mul_comm]
  exact mul_le_mul (by linarith) hz (abs_nonneg _) (by norm_num)

theorem Placed.height (hp : Placed x z p r a w l) :
    heightScore l x = altitude p (a 0) (a 1) := by
  rw [heightScore,hp.at_pole,hp.label,hp.label]
  simp only [altitude,sub_sub_sub_cancel_right]

end RsaFormal.ForceFront.DiskDecision
