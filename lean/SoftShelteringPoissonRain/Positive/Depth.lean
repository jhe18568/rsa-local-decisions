import SoftShelteringPoissonRain.Positive.Schedule

/-! # The probability error for cutting the number of nonempty layers -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Task

def fewer (Q : Task) (S : Scene) : ℕ → Sky → Prop
  | 0,_ => False
  | j+1,X => Q.enough S X ∅ ∨ ∃ k : ℕ, Q.branch S (fun L => fewer L S j) k X

variable {Q : Task} {S : Scene} {Ω : Set Pose} {X : Sky}
    {z : Point} {r d t : ℝ} {i k : ℕ}

theorem fewer_cert (h : Q.fewer S k X) : ∃ n, Q.cert S n X := by
  induction k generalizing Q with
  | zero => exact h.elim
  | succ k ih =>
    rcases h with h|⟨m,x,hs,hl,hg,h⟩
    · exact ⟨0,by rw [cert]; exact .inl h⟩
    obtain ⟨n,hn⟩ := ih h
    exact ⟨n+(m+1),by rw [cert]; exact .inr ⟨m,by omega,x,hs,hl,hg,by simpa⟩⟩

theorem Family.fewer {E : Type*} [MeasurableSpace E] {Q : E → Task} (h : Family Q)
    (S : Scene) {f : E → Sample} (hf : Measurable f) (n : ℕ) :
    Measurable (fun e => (Q e).fewer S n (raw (f e))) := by
  induction n generalizing E with
  | zero => exact measurable_const
  | succ n ih =>
    refine (h.empty S hf).or (Measurable.exists fun k =>
      select_n (k+1) hf (A := fun e x => (Q e).legal S x ∧ (Q e).gain S x (raw (f e)) ∧
        ((Q e).next S x).fewer S n (raw (f e))) ?_)
    have h' : Family (Q ∘ Prod.fst : E × RowT (k+1) → Task) := h.comp measurable_fst
    exact (h'.legal S measurable_snd).and ((h'.gain S measurable_snd (hf.comp measurable_fst)).and
      (ih (h'.next S measurable_snd) (hf.comp measurable_fst)))

def Timed (Q : Task) (t : ℝ) := Q.A ⊆ earlier t ∧ Q.mark ⊆ earlier t

theorem timed_next (Q : Task) (S : Scene) (x : RowT (k+1)) :
    (Q.next S x).Timed (cutoff x) := ⟨fun _ h => h.2.1,empty_subset _⟩

theorem gain.lt {x : RowT (k+1)} (hg : Q.gain S x X) (ht : Q.Timed t) : cutoff x < t := by
  by_contra! he
  apply hg.2
  refine ⟨hg.1.1.imp_right ?_,fun p hp ha => ?_⟩
  · rintro ⟨q,hq,hq'⟩
    exact ⟨q,⟨hq,(show q.2 < t from ht.2 hq').trans_le he⟩,hq'⟩
  · obtain ⟨q,hq,hq',hc⟩ := hg.1.2 p hp ha
    exact ⟨q,⟨hq,hq'.trans_lt ((show p.2 < t from ht.1 ha).trans_le he)⟩,hq',hc⟩

theorem Sweep.long (h : Q.Sweep S Ω z r d i) (ht : Turns Ω)
    (hx : RegularRain S univ X) (hp : Q.pass S X) (hn : ¬ Q.fewer S k X) (hv : Q.Timed t) :
    descends (fun j => bandAt Ω z r d (i+j)) k 0 t X := by
  induction k generalizing Q i t with
  | zero => trivial
  | succ k ih =>
    have he : ¬ Q.enough S X ∅ := fun hh => hn (.inl hh)
    obtain ⟨m,x,hl,hg,hf⟩ := extract h.sees h.borel.localSet (h.bounded ht) hx.1 hx.2.1 hp he
    have hs := hf.inside.trans (Q.kept_sub S X)
    have hn' : ¬ (Q.next S x).fewer S k X :=
      fun hh => hn (.inr ⟨m,x,hs,hl,hg,hh⟩)
    have hi := ih (h.next hl) (hf.requires h.valid hx.1 hx.2.1) hn' (timed_next _ _ _)
    have he' : (fun j => bandAt Ω z r d (i+1+j)) = fun j => bandAt Ω z r d (i+(j+1)) :=
      funext fun j => by rw [show i+1+j = i+(j+1) by omega]
    rw [he'] at hi
    have hh : x (Fin.last m) ∈ X := hs ⟨_,rfl⟩
    exact descends_prepend hh (h.band (hl.1 _)) (hg.lt hv) (hx.2.2 hh).2 hi

theorem depth_error (h : Q.Sweep S Ω z r d 0) (ho : MeasurableSet Ω) (ht : Turns Ω)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hv : Q.Timed t) (hp : 0 ≤ t) (k : ℕ) :
    Q.H S ≤ storm {ω | Q.fewer S k (raw ω)} + ENNReal.ofReal (birth (speed r d) k t) := by
  let A := {ω | Q.fewer S k (raw ω)}
  let B := {ω | descends (bandAt Ω z r d) k 0 t (raw ω)}
  have he : Q.H S ≤ storm (A ∪ B) := by
    apply measure_mono_ae
    filter_upwards [regular S MeasurableSet.univ] with ω hx
    intro ha
    by_cases hn : Q.fewer S k (raw ω)
    · exact .inl hn
    · exact .inr (by simpa only [B,mem_ofPred_eq,zero_add] using h.long ht hx ha hn hv)
  refine (he.trans (measure_union_le _ _)).trans (add_le_add le_rfl ?_)
  simpa only [sub_zero,B,pathProb] using linear_path (band_meas ho z r d) (band_bounded ht z r d)
    (speed_nonneg r d) (band_rate Ω z hr hd) k le_rfl hp

theorem disk_depth (h : Q.Sweep S Ω z 4 1 0) (ho : MeasurableSet Ω) (ht : Turns Ω)
    (hv : Q.Timed t) (hp : 0 ≤ t) (k : ℕ) :
    Q.H S ≤ storm {ω | Q.fewer S k (raw ω)} + ENNReal.ofReal (birth (8*Real.pi) k t) := by
  have he : speed 4 1 = 8*Real.pi := by norm_num [speed]; ring
  rw [← he]
  exact depth_error h ho ht (by norm_num) (by norm_num) hv hp k

end Task

end RsaFormal.ForceFront.Positive
