import OldestOpen.Khawwam.CircleFrontier
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Algebra.Group.Subgroup

open Filter Topology Set
open scoped OnePoint
namespace OldestOpen.Khawwam

variable {G : Type*} [TopologicalSpace G] [AddCommGroup G]
  [IsTopologicalAddGroup G] [T2Space G]

theorem subgroup_translate_compl (H : AddSubgroup G) (h : H) :
    (Homeomorph.addLeft (h : G)) '' (H : Set G)ᶜ = (H : Set G)ᶜ := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩ hz
    apply hy
    have ht := H.sub_mem hz h.property
    change (h : G)+y-(h : G) ∈ H at ht
    change y ∈ H
    simpa only [add_sub_cancel_left] using ht
  · intro hz
    refine ⟨-(h : G)+z,?_,by simp⟩
    intro ht
    apply hz
    have hh := H.add_mem h.property ht
    simpa using hh

theorem subgroup_component_preserved (H : AddSubgroup G) (x : G)
    (hx : x ∈ (H : Set G)ᶜ) (h : H)
    (hh : (h : G)+x ∈ connectedComponentIn (H : Set G)ᶜ x) :
    (Homeomorph.addLeft (h : G)) '' connectedComponentIn (H : Set G)ᶜ x =
      connectedComponentIn (H : Set G)ᶜ x := by
  rw [(Homeomorph.addLeft (h : G)).image_connectedComponentIn hx,
    subgroup_translate_compl]
  exact (connectedComponentIn_eq hh).symm

theorem subgroup_discrete_of_component_finite_frontier
    (H : AddSubgroup G) (x : G) (hx : x ∈ (H : Set G)ᶜ)
    (ho : IsOpen (connectedComponentIn (H : Set G)ᶜ x))
    (hf : (frontier (connectedComponentIn (H : Set G)ᶜ x)).Finite)
    (hne : (frontier (connectedComponentIn (H : Set G)ᶜ x)).Nonempty) :
    DiscreteTopology H := by
  classical
  let I := connectedComponentIn (H : Set G)ᶜ x
  let S := frontier I
  obtain ⟨y,hy⟩ := hne
  have hxnear : ∀ᶠ h : H in 𝓝 0, (h : G)+x ∈ I := by
    have hc : Continuous (fun h : H => (h : G)+x) := continuous_subtype_val.add continuous_const
    have ht : Tendsto (fun h : H => (h : G)+x) (𝓝 0) (𝓝 x) := by
      simpa only [AddSubgroup.coe_zero,zero_add] using hc.continuousAt (x := 0) |>.tendsto
    exact ht.eventually (ho.mem_nhds (mem_connectedComponentIn hx))
  have hsep : (S \ {y})ᶜ ∈ 𝓝 y :=
    (hf.sdiff).isClosed.compl_mem_nhds (by simp)
  have hynear : ∀ᶠ h : H in 𝓝 0, (h : G)+y ∉ S \ {y} := by
    have hc : Continuous (fun h : H => (h : G)+y) := continuous_subtype_val.add continuous_const
    have ht : Tendsto (fun h : H => (h : G)+y) (𝓝 0) (𝓝 y) := by
      simpa only [AddSubgroup.coe_zero,zero_add] using hc.continuousAt (x := 0) |>.tendsto
    exact ht.eventually hsep
  have hz : ∀ᶠ h : H in 𝓝 0, h=0 := by
    filter_upwards [hxnear,hynear] with h hh hhy
    have hI := subgroup_component_preserved H x hx h hh
    have hS : (Homeomorph.addLeft (h : G)) '' S = S := by
      change (Homeomorph.addLeft (h : G)) '' frontier I = frontier I
      rw [(Homeomorph.addLeft (h : G)).image_frontier]
      exact congrArg frontier hI
    have hmem : (h : G)+y ∈ S := by
      rw [← hS]
      exact mem_image_of_mem _ hy
    have heq : (h : G)+y = y := by
      by_contra hne
      exact hhy ⟨hmem,hne⟩
    apply Subtype.ext
    exact add_right_cancel (show (h : G)+y=0+y by simpa using heq)
  apply discreteTopology_of_isOpen_singleton_zero
  apply isOpen_iff_mem_nhds.mpr
  intro h hh
  have hh : h=0 := hh
  subst h
  exact hz

theorem finite_closed_proper_circle_subgroup
    (e : G ≃ₜ OnePoint ℝ) (he : e 0 = (∞ : OnePoint ℝ))
    (H : AddSubgroup G) (hclosed : IsClosed (H : Set G)) (hproper : H ≠ ⊤) :
    (H : Set G).Finite := by
  classical
  letI : CompactSpace G := e.symm.compactSpace
  letI : ConnectedSpace G := e.connectedSpace_iff.mpr inferInstance
  obtain ⟨x,hx⟩ : ∃ x : G, x ∉ H := by
    by_contra h
    push Not at h
    apply hproper
    ext x
    simp only [AddSubgroup.mem_top,iff_true]
    exact h x
  let I := connectedComponentIn (H : Set G)ᶜ x
  have hzero : (0 : G) ∉ I := fun hz =>
    (connectedComponentIn_subset (H : Set G)ᶜ x hz) H.zero_mem
  have hinftyU : (∞ : OnePoint ℝ) ∉ e '' (H : Set G)ᶜ := by
    rintro ⟨z,hz,hze⟩
    have hz0 : z=0 := e.injective (hze.trans he.symm)
    subst z
    exact hz H.zero_mem
  have hopen : IsOpen I := by
    apply e.isOpen_image.mp
    change IsOpen (e '' connectedComponentIn (H : Set G)ᶜ x)
    rw [e.image_connectedComponentIn hx]
    exact onePoint_component_open (e.isOpenMap _ hclosed.isOpen_compl)
      hinftyU (mem_image_of_mem e hx)
  have hfin : (frontier I).Finite := by
    have hconn : IsPreconnected (e '' I) :=
      isPreconnected_connectedComponentIn.image e e.continuous.continuousOn
    have hinftyI : (∞ : OnePoint ℝ) ∉ e '' I := by
      rintro ⟨z,hz,hze⟩
      exact hzero (e.injective (hze.trans he.symm) ▸ hz)
    have hf := finite_frontier_onePoint_preconnected hconn hinftyI
    rw [← e.image_frontier] at hf
    exact (finite_image_iff e.injective.injOn).mp hf
  have hne : (frontier I).Nonempty := by
    apply nonempty_frontier_iff.mpr
    refine ⟨⟨x,mem_connectedComponentIn hx⟩,?_⟩
    intro hall
    apply hzero
    rw [hall]
    trivial
  letI : DiscreteTopology H := subgroup_discrete_of_component_finite_frontier H x hx hopen hfin hne
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hclosed.isCompact
  letI : Finite H := finite_of_compact_of_discrete
  exact Set.toFinite _

theorem dense_infinite_circle_subgroup
    (e : G ≃ₜ OnePoint ℝ) (he : e 0 = (∞ : OnePoint ℝ))
    (H : AddSubgroup G) (hH : (H : Set G).Infinite) : Dense (H : Set G) := by
  have htop : H.topologicalClosure = ⊤ := by
    by_contra h
    exact hH ((finite_closed_proper_circle_subgroup e he H.topologicalClosure
      H.isClosed_topologicalClosure h).subset H.le_topologicalClosure)
  apply dense_iff_closure_eq.mpr
  simpa only [AddSubgroup.topologicalClosure_coe,AddSubgroup.coe_top] using
    congrArg (fun K : AddSubgroup G => (K : Set G)) htop

theorem realPoint_dense_infinite_subgroup (B : ℝ) (hB : B ≠ 0)
    (H : AddSubgroup (realShortCurve B).Point) (hH : (H : Set (realShortCurve B).Point).Infinite) :
    letI := realPointTopology B hB
    Dense (H : Set (realShortCurve B).Point) := by
  letI := realPointTopology B hB
  letI : IsTopologicalAddGroup (realShortCurve B).Point := realPoint_isTopologicalAddGroup B hB
  letI : T2Space (realShortCurve B).Point := (realPointChartHomeomorph B hB).isEmbedding.t2Space
  exact dense_infinite_circle_subgroup (realPointChartHomeomorph B hB) (by rfl) H hH

theorem realPoint_denseRange_zsmul (B : ℝ) (hB : B ≠ 0)
    (P : (realShortCurve B).Point) (hP : ¬ IsOfFinAddOrder P) :
    letI := realPointTopology B hB
    DenseRange (fun n : ℤ => n • P) := by
  letI := realPointTopology B hB
  have hi : (range (fun n : ℤ => n • P)).Infinite :=
    Set.infinite_range_of_injective (injective_zsmul_iff_not_isOfFinAddOrder.mpr hP)
  have hh : ((AddSubgroup.zmultiples P : AddSubgroup (realShortCurve B).Point) :
      Set (realShortCurve B).Point).Infinite := by
    simpa only [AddSubgroup.coe_zmultiples] using hi
  simpa only [AddSubgroup.coe_zmultiples,DenseRange] using
    realPoint_dense_infinite_subgroup B hB (AddSubgroup.zmultiples P) hh

theorem realPoint_multiple_hits_open (B : ℝ) (hB : B ≠ 0)
    (P : (realShortCurve B).Point) (hP : ¬ IsOfFinAddOrder P)
    (U : Set (realShortCurve B).Point) :
    letI := realPointTopology B hB
    IsOpen U → U.Nonempty → ∃ n : ℤ, n • P ∈ U := by
  letI := realPointTopology B hB
  intro hU hne
  exact (realPoint_denseRange_zsmul B hB P hP).exists_mem_open hU hne

end OldestOpen.Khawwam
