import OldestOpen.Khawwam.RealGroupTopology
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.DenselyOrdered

open Filter Topology Set
open scoped OnePoint
namespace OldestOpen.Khawwam

theorem finite_frontier_real_preconnected {s : Set ℝ} (hs : IsPreconnected s) :
    (frontier s).Finite := by
  have hi (a : ℝ) : (frontier (Ici a)).Finite := by simp only [frontier_Ici]; exact finite_singleton _
  have ho (a : ℝ) : (frontier (Ioi a)).Finite := by simp only [frontier_Ioi]; exact finite_singleton _
  have hi' (a : ℝ) : (frontier (Iic a)).Finite := by simp only [frontier_Iic]; exact finite_singleton _
  have ho' (a : ℝ) : (frontier (Iio a)).Finite := by simp only [frontier_Iio]; exact finite_singleton _
  have hf {u v : Set ℝ} (hu : (frontier u).Finite) (hv : (frontier v).Finite) :
      (frontier (u ∩ v)).Finite := (hu.union hv).subset ((frontier_inter_subset u v).trans (union_subset_union inter_subset_left inter_subset_right))
  have hcc (a b : ℝ) : (frontier (Icc a b)).Finite := by
    simpa only [Ici_inter_Iic] using hf (hi a) (hi' b)
  have hco (a b : ℝ) : (frontier (Ico a b)).Finite := by
    simpa only [Ici_inter_Iio] using hf (hi a) (ho' b)
  have hoc (a b : ℝ) : (frontier (Ioc a b)).Finite := by
    simpa only [Ioi_inter_Iic] using hf (ho a) (hi' b)
  have hoo (a b : ℝ) : (frontier (Ioo a b)).Finite := by
    simpa only [Ioi_inter_Iio] using hf (ho a) (ho' b)
  have h := hs.mem_intervals
  simp only [mem_insert_iff,mem_singleton_iff] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact hcc _ _
  · rw [h]; exact hco _ _
  · rw [h]; exact hoc _ _
  · rw [h]; exact hoo _ _
  · rw [h]; exact hi _
  · rw [h]; exact ho _
  · rw [h]; exact hi' _
  · rw [h]; exact ho' _
  · rw [h]; simp
  · rw [h]; simp

theorem finite_frontier_onePoint_preconnected {s : Set (OnePoint ℝ)}
    (hs : IsPreconnected s) (hinfty : ∞ ∉ s) : (frontier s).Finite := by
  have hrange : s ⊆ range (fun y : ℝ => (y : OnePoint ℝ)) := by
    intro z hz
    cases z using OnePoint.rec with
    | infty => exact False.elim (hinfty hz)
    | coe y => exact ⟨y,rfl⟩
  have hc : IsPreconnected ((fun y : ℝ => (y : OnePoint ℝ)) ⁻¹' s) :=
    hs.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap hrange
  have hf := finite_frontier_real_preconnected hc
  apply ((hf.image (fun y : ℝ => (y : OnePoint ℝ))).insert ∞).subset
  intro z hz
  cases z using OnePoint.rec with
  | infty => exact mem_insert _ _
  | coe y =>
    apply mem_insert_of_mem
    refine ⟨y,?_,rfl⟩
    rw [← OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage
      OnePoint.continuous_coe s]
    exact hz

theorem onePoint_component_open {U : Set (OnePoint ℝ)}
    (hU : IsOpen U) (hinfty : ∞ ∉ U) {x : OnePoint ℝ} (hx : x ∈ U) :
    IsOpen (connectedComponentIn U x) := by
  cases x using OnePoint.rec with
  | infty => exact False.elim (hinfty hx)
  | coe a =>
    let f : ℝ → OnePoint ℝ := fun y => y
    let S := f ⁻¹' U
    let I := connectedComponentIn U (a : OnePoint ℝ)
    have hrange : I ⊆ range f := by
      intro z hz
      have hzU := connectedComponentIn_subset U (a : OnePoint ℝ) hz
      cases z using OnePoint.rec with
      | infty => exact False.elim (hinfty hzU)
      | coe y => exact ⟨y,rfl⟩
    have hpre : IsPreconnected (f ⁻¹' I) :=
      isPreconnected_connectedComponentIn.preimage_of_isOpenMap
        OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap hrange
    have hback : f ⁻¹' I ⊆ connectedComponentIn S a :=
      hpre.subset_connectedComponentIn (mem_connectedComponentIn hx)
        (preimage_mono (connectedComponentIn_subset U (a : OnePoint ℝ)))
    have hforward : f '' connectedComponentIn S a ⊆ I :=
      (isPreconnected_connectedComponentIn.image f
        OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
          (mem_image_of_mem f (mem_connectedComponentIn hx))
          (by rintro z ⟨y,hy,rfl⟩; exact connectedComponentIn_subset S a hy)
    have heq : I = f '' connectedComponentIn S a := by
      apply Subset.antisymm _ hforward
      intro z hz
      obtain ⟨y,rfl⟩ := hrange hz
      exact ⟨y,hback hz,rfl⟩
    change IsOpen I
    rw [heq]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _
      ((hU.preimage OnePoint.continuous_coe).connectedComponentIn)

end OldestOpen.Khawwam
