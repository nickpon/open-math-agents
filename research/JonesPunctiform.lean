import JonesGraph

namespace Erdos910Jones
open Set Topology

/-- A set of graph points fills its horizontal interior after taking its ambient closure. -/
theorem vertical_slab_subset_closure {f : ℝ → Plane} (hf : Hits f) {Y : Set Space}
    (hY : Y ⊆ graphOf f) : Prod.fst ⁻¹' interior (Prod.fst '' Y) ⊆ closure Y := by
  intro z hz
  rw [mem_closure_iff]
  intro W hw hzw
  let U := W ∩ Prod.fst ⁻¹' interior (Prod.fst '' Y)
  have ho : IsOpen U := hw.inter (isOpen_interior.preimage continuous_fst)
  obtain ⟨p,hp,hg⟩ := (graph_dense hf).inter_open_nonempty U ho ⟨z,hzw,hz⟩
  obtain ⟨q,hq,he⟩ := interior_subset hp.2
  have eq : q = p :=
    Prod.ext he ((hY hq : q.2 = f q.1).trans ((congrArg f he).trans hg.symm))
  exact ⟨p,hp.1,eq ▸ hq⟩

/-- All compact connected subsets of the counterexample are singletons. -/
theorem compact_connected_subsingleton {f : ℝ → Plane} (hf : Hits f)
    {Y : Set Space} (hY : Y ⊆ graphOf f) (hk : IsCompact Y) (hc : IsConnected Y) :
    Y.Subsingleton := by
  intro a ha b hb
  by_contra hab
  have inImage : (Prod.fst '' Y).Nontrivial := by
    refine ⟨a.1,⟨a,ha,rfl⟩,b.1,⟨b,hb,rfl⟩,?_⟩
    intro he
    apply hab
    exact Prod.ext he ((hY ha : a.2 = f a.1).trans ((congrArg f he).trans (hY hb).symm))
  obtain ⟨u,hu,v,hv,huv⟩ := nontrivial_iff_exists_lt.mp inImage
  have hI := (hc.2.image _ continuous_fst.continuousOn).Icc_subset hu hv
  obtain ⟨t,hut,htv⟩ := exists_between huv
  let z : Space := (t,((f t).1+1, (f t).2))
  have hz : z ∉ Y := by
    intro hy
    have he := congrArg Prod.fst (show z.2 = f z.1 from hY hy)
    dsimp [z] at he
    linarith
  have hsub : Ioo u v ⊆ Prod.fst '' Y := Ioo_subset_Icc_self.trans hI
  have hcl := vertical_slab_subset_closure hf hY
    (show z ∈ Prod.fst ⁻¹' interior (Prod.fst '' Y) from
      (interior_maximal hsub isOpen_Ioo) ⟨hut,htv⟩)
  exact hz (hk.isClosed.closure_eq ▸ hcl)

end Erdos910Jones
