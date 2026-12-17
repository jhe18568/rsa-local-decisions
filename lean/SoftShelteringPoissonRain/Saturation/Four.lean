import SoftShelteringPoissonRain.Saturation.Disk

/-! # Four genuine closed center disks with two direct competitors -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering
namespace Disk
variable {g : ℝ} {b : Bool} {p q : Pose}

def r : ℝ := 1/64
def critical := 1-2*r
def limit := 1+2*r
def aim (b : Bool) : Point := (if b then 2/5 else -(2/5),0)
def rival (g : ℝ) (b : Bool) : Point := (if b then g/2 else -(g/2),4/5)

def goals := ⋃ b, win (aim b) r
def rivals (g : ℝ) := ⋃ b, win (rival g b) r

theorem four_compact (g : ℝ) : IsCompact (goals ∪ rivals g) :=
  (isCompact_iUnion fun _ => win_compact _ _).union (isCompact_iUnion fun _ => win_compact _ _)

def four (g : ℝ) : Scene :=
  ⟨K,compact,solid,goals ∪ rivals g,(four_compact g).measurableSet,
    (four_compact g).isBounded,1,zero_lt_one⟩

def task (g : ℝ) := covers (four g) 0

theorem rpos : 0 < r := by norm_num [r]

theorem center_mem (z : Point) {s : ℝ} (hs : 0 ≤ s) : ((0,z) : Pose) ∈ win z s :=
  ⟨⟨le_rfl,by positivity⟩,by simpa [roundDisk,euclid]⟩

theorem goal_in {g} (hp : p ∈ win (aim b) r) : p ∈ (task g).C := by
  have hd : euclid 0 (aim b) = 2/5 := by
    rw [← sq_eq_sq₀ (euclid_nn _ _) (by norm_num),euclid_sq]
    cases b <;> norm_num [aim]
  refine ⟨.inl (mem_iUnion.mpr ⟨b,hp⟩),(covers_iff (S := four g) rfl p 0).mpr ?_⟩
  have h : euclid p.2 (aim b) ≤ 1/64 := hp.2
  exact (euclid_tri _ (aim b) _).trans_lt (by rw [euclid_sym _ p.2]; linarith)

theorem rival_out (hp : p ∈ win (rival g b) r) : p ∉ (task g).C := by
  intro h
  have hb := (covers_iff (S := four g) rfl p 0).mp h.2
  have hd : 4/5 ≤ euclid 0 (rival g b) := by
    apply (sq_le_sq₀ (by norm_num) (euclid_nn _ _)).mp
    rw [euclid_sq]
    simp only [rival,Prod.fst_zero,Prod.snd_zero]
    nlinarith [sq_nonneg (0 - (if b then g/2 else -(g/2)))]
  have he := hd.trans ((euclid_tri _ p.2 _).trans (add_le_add hb.le
    (show euclid p.2 (rival g b) ≤ 1/64 from hp.2)))
  norm_num at he

theorem dist_windows {c d : Point} {a : ℝ} (hp : p ∈ win c a) (hq : q ∈ win d a) :
    euclid p.2 q.2 ≤ 2*a + euclid c d ∧ euclid c d ≤ 2*a + euclid p.2 q.2 := by
  have h₁ : euclid p.2 c ≤ a := hp.2
  have h₂ : euclid q.2 d ≤ a := hq.2
  constructor
  · refine (euclid_tri _ c _).trans ?_
    linarith [euclid_tri c d q.2,euclid_sym d q.2]
  · refine (euclid_tri _ p.2 _).trans ?_
    linarith [euclid_tri p.2 q.2 d,euclid_sym c p.2]

theorem same_side (hg : g ∈ Icc critical limit) (hp : p ∈ win (rival g b) r)
    (hq : q ∈ win (aim b) r) : (four g).collide p q := by
  have hd : euclid (rival g b) (aim b) < critical := by
    rw [← sq_lt_sq₀ (euclid_nn _ _) (by norm_num [critical,r]),euclid_sq]
    have hl : 31/32 ≤ g := by convert hg.1 using 1; norm_num [critical,r]
    have hu : g ≤ 33/32 := by convert hg.2 using 1; norm_num [limit,r]
    cases b <;> norm_num [rival,aim,critical,r] <;> nlinarith
  rw [collision rfl]
  exact (dist_windows hp hq).1.trans_lt (by unfold critical at hd; linarith)

theorem opposite (hg : g ∈ Icc critical limit) (hp : p ∈ win (rival g b) r)
    (hq : q ∈ win (aim (!b)) r) : ¬ (four g).collide p q := by
  have hd : limit ≤ euclid (rival g b) (aim (!b)) := by
    rw [← sq_le_sq₀ (by norm_num [limit,r]) (euclid_nn _ _),euclid_sq]
    have hl : 31/32 ≤ g := by convert hg.1 using 1; norm_num [critical,r]
    cases b <;> norm_num [rival,aim,limit,r] <;> nlinarith
  rw [collision rfl]
  exact not_lt.mpr (by unfold limit at hd; linarith [(dist_windows hp hq).2])

theorem C_eq (g : ℝ) : (task g).C = goals := by
  ext p
  constructor
  · intro h
    rcases (task g).sub h with hp|hp
    · exact hp
    · obtain ⟨b,hb⟩ := mem_iUnion.mp hp
      exact (rival_out hb h).elim
  · intro h
    obtain ⟨b,hb⟩ := mem_iUnion.mp h
    exact goal_in hb

theorem H_eq (hg : g ∈ Icc critical limit) : (task g).H = rivals g := by
  ext p
  constructor
  · intro h
    exact ((task g).H_sub h).resolve_left fun hp => h.1.2 ((C_eq g).symm ▸ hp)
  · intro h
    obtain ⟨b,hb⟩ := mem_iUnion.mp h
    have hq := center_mem (aim b) rpos.le
    exact ⟨⟨.inr h,rival_out hb⟩,_,goal_in hq,same_side hg hb hq⟩

theorem live (g : ℝ) : 0 < (task g).v ∅ := by
  rw [Zone.initial_volume,C_eq]
  exact (win_pos (aim false) rpos).trans_le (measure_mono (subset_iUnion (fun b => win (aim b) r) false))

theorem no_single (hg : g ∈ Icc critical limit) : (task g).J ∅ 1 = 0 := by
  have h : (task g).witness ∅ 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hp := hx.1 0
    rw [Zone.D_empty,H_eq hg] at hp
    obtain ⟨b,hb⟩ := mem_iUnion.mp hp
    have hs : win (aim (!b)) r ⊆ (task g).V (∅ ∪ cfg ⟨1,x⟩) := by
      intro q hq
      refine ⟨goal_in hq,(task g).sub (goal_in hq),?_⟩
      simp only [Finset.empty_union,cfg_mem,Fin.exists_fin_one,forall_eq']
      exact fun h => opposite hg hb hq (sym (four g) h)
    have hj : 0 < (four g).window.μ (win (aim (!b)) r) := by
      rw [local_measure (show win (aim (!b)) r ⊆ (four g).F from
        fun _ h => (task g).sub (goal_in h))]
      exact win_pos _ rpos
    exact (hj.trans_le (measure_mono hs)).ne' hx.2.2
  rw [Zone.J,h,measure_empty]

end Disk
end RsaFormal.ForceFront.Saturation
