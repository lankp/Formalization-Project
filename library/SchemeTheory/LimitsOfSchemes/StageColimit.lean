/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxChain/StageIndex.lean,
StacksFrontier/AlgebraicGeometry/LimitApproxClose/StageDiagram.lean,
StacksFrontier/AlgebraicGeometry/LimitApproxClose/StageCharted.lean,
StacksFrontier/AlgebraicGeometry/LimitApproxClose/Inclusion.lean,
StacksFrontier/AlgebraicGeometry/LimitApproxClose/StageLeg.lean,
StacksFrontier/AlgebraicGeometry/LimitApproxClose/StageColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.Exists
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.CompatibleOpens
public import SchemeTheory.LimitsOfSchemes.LimitApproxFunctor.Shrinking

/-!
# Distinguished subalgebras at the stages of a diagram of rings

Let `F : K ⥤ CommRingCat` be a diagram of rings over a preorder and let `P` single out subalgebras
of each `F.obj k`. The pairs `(k, A)` of a stage and a distinguished subalgebra form a preorder:
`(k, A)` is below `(k', A')` if `k ≤ k'` and the transition carries `A` into `A'`. They serve to
write a scheme as a limit of schemes of finite type over the integers ([Stacks, Tag 07RN]), where
the stages of an approximating system are glued with the spectra of the `A` along models of the
overlap.

## Main definitions

* `DCAG.StageSubalgebra`: the preorder of pairs.
* `DCAG.StageSubalgebra.ringDiagram` and `DCAG.StageSubalgebra.specDiagram`: the diagram of the
  distinguished subalgebras and the inverse system of their spectra.
* `AlgebraicGeometry.compatibleOpensInclusion`: the inclusion of a compatible family of opens.
* `DCAG.StageSubalgebra.specLeg` and `DCAG.StageSubalgebra.openInclusionLeg`: the two legs of the
  glueing.

## Main results

* `DCAG.StageSubalgebra.isDirected`: the pairs are directed if the distinguished subalgebras are
  finitely generated and cofinal.
* `DCAG.StageSubalgebra.nonempty_isColimit_ringCocone`: then the colimit of `F` is that of the
  distinguished subalgebras.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe v w u

namespace DCAG

variable {K : Type u} [Preorder K] (F : K ⥤ CommRingCat.{u})
  (P : ∀ k : K, Subalgebra ℤ (F.obj k) → Prop)

/-- The type of pairs of a stage `k` together with a distinguished subalgebra of the ring
`F.obj k`. -/
def StageSubalgebra : Type u := Σ k : K, {A : Subalgebra ℤ (F.obj k) // P k A}

namespace StageSubalgebra

variable {F P}

/-- The image of a subalgebra under a transition morphism of the diagram of rings. -/
def transport {k k' : K} (h : k ≤ k') (A : Subalgebra ℤ (F.obj k)) :
    Subalgebra ℤ (F.obj k') :=
  A.map (F.map (homOfLE h)).hom.toIntAlgHom

/-- Transport along `k ≤ k` is the identity. -/
lemma transport_rfl {k : K} (A : Subalgebra ℤ (F.obj k)) : transport (le_refl k) A = A := by
  rw [transport, Subsingleton.elim (homOfLE (le_refl k)) (𝟙 k), F.map_id]
  exact Subalgebra.map_id A

/-- Transport along `k ≤ k'` followed by transport along `k' ≤ k''` is transport along `k ≤ k''`. -/
lemma transport_transport {k k' k'' : K} (h : k ≤ k') (h' : k' ≤ k'')
    (A : Subalgebra ℤ (F.obj k)) :
    transport h' (transport h A) = transport (h.trans h') A := by
  rw [transport, transport, transport, Subalgebra.map_map,
    Subsingleton.elim (homOfLE (h.trans h')) (homOfLE h ≫ homOfLE h'), F.map_comp]
  rfl

/-- Transport is monotone in the subalgebra. -/
lemma transport_mono {k k' : K} (h : k ≤ k') {A B : Subalgebra ℤ (F.obj k)} (hAB : A ≤ B) :
    transport h A ≤ transport h B :=
  Subalgebra.map_mono hAB

/-- The order on the index: a later stage whose subalgebra absorbs the image of the earlier one. -/
instance instPreorder : Preorder (StageSubalgebra F P) where
  le j j' := ∃ h : j.1 ≤ j'.1, transport h j.2.1 ≤ j'.2.1
  le_refl j := ⟨le_rfl, (transport_rfl j.2.1).le⟩
  le_trans := by
    rintro j j' j'' ⟨h, hA⟩ ⟨h', hA'⟩
    refine ⟨h.trans h', ?_⟩
    rw [← transport_transport h h']
    exact (transport_mono h' hA).trans hA'

/-- The projection of the index of pairs to the stages. -/
def proj : StageSubalgebra F P →o K where
  toFun j := j.1
  monotone' _ _ h := h.1

/-- The projection of a pair is its stage. -/
@[simp] lemma proj_apply (j : StageSubalgebra F P) : proj j = j.1 := rfl

/-- The projection to the stages has cofinal image as soon as every stage carries a distinguished
subalgebra. -/
lemma exists_le_proj (hne : ∀ k, ∃ A, P k A) (k : K) :
    ∃ j : StageSubalgebra F P, k ≤ proj j :=
  (hne k).elim fun A hA ↦ ⟨⟨k, A, hA⟩, le_rfl⟩

/-- The type of pairs is nonempty when `K` is nonempty and every stage carries a distinguished
subalgebra. -/
lemma nonempty [Nonempty K] (hne : ∀ k, ∃ A, P k A) : Nonempty (StageSubalgebra F P) :=
  (exists_le_proj hne (Classical.arbitrary K)).elim fun j _ ↦ ⟨j⟩

/-- The pairs are directed as soon as the stages are directed and the distinguished subalgebras are
finitely generated and cofinal among the finitely generated subalgebras at each stage. -/
lemma isDirected [IsDirected K (· ≤ ·)]
    (hfg : ∀ (k : K) (A : Subalgebra ℤ (F.obj k)), P k A → A.FG)
    (hcof : ∀ (k : K) (C : Subalgebra ℤ (F.obj k)), C.FG → ∃ A, P k A ∧ C ≤ A) :
    IsDirected (StageSubalgebra F P) (· ≤ ·) := by
  refine ⟨fun j j' ↦ ?_⟩
  obtain ⟨k, hk, hk'⟩ := directed_of (· ≤ ·) j.1 j'.1
  obtain ⟨A, hA, hAle⟩ := hcof k (transport hk j.2.1 ⊔ transport hk' j'.2.1)
    (((hfg _ _ j.2.2).map _).sup ((hfg _ _ j'.2.2).map _))
  exact ⟨⟨k, A, hA⟩, ⟨hk, le_sup_left.trans hAle⟩, ⟨hk', le_sup_right.trans hAle⟩⟩

end StageSubalgebra

end DCAG

namespace DCAG.StageSubalgebra

variable {K : Type u} [Preorder K] {F : K ⥤ CommRingCat.{u}}
  {P : ∀ k : K, Subalgebra ℤ (F.obj k) → Prop}

/-- The stage of a pair of the index. -/
def stage (j : StageSubalgebra F P) : K := j.1

/-- The distinguished subalgebra of a pair of the index. -/
def sub (j : StageSubalgebra F P) : Subalgebra ℤ (F.obj (stage j)) := j.2.1

/-- The stage inequality underlying an inequality of pairs. -/
lemma le_stage {j k : StageSubalgebra F P} (h : j ≤ k) : stage j ≤ stage k :=
  h.elim fun h _ ↦ h

/-- The transport condition underlying an inequality of pairs, at the canonical stage inequality. -/
lemma transport_le {j k : StageSubalgebra F P} (h : j ≤ k) :
    transport (le_stage h) (sub j) ≤ sub k :=
  h.elim fun _ hle ↦ hle

/-- The transition map of the diagram of distinguished subalgebras, as an algebra map. It is the
transition of the diagram of rings, restricted to the subalgebra at the source and corestricted to
the subalgebra at the target. -/
def inclusionAlgHom {j k : StageSubalgebra F P} (h : j ≤ k) : sub j →ₐ[ℤ] sub k :=
  ((F.map (homOfLE (le_stage h))).hom.toIntAlgHom.comp (sub j).val).codRestrict (sub k)
    fun a ↦ transport_le h (Subalgebra.mem_map.mpr ⟨a.1, a.2, rfl⟩)

/-- On underlying elements, `inclusionAlgHom h` is the transition map of `F`. -/
@[simp]
lemma inclusionAlgHom_coe {j k : StageSubalgebra F P} (h : j ≤ k) (a : sub j) :
    (inclusionAlgHom h a : F.obj (stage k)) =
      F.map (homOfLE (le_stage h)) (a : F.obj (stage j)) :=
  rfl

/-- The transition map of the diagram of distinguished subalgebras. -/
def inclusionHom {j k : StageSubalgebra F P} (h : j ≤ k) :
    CommRingCat.of (sub j) ⟶ CommRingCat.of (sub k) :=
  CommRingCat.ofHom (inclusionAlgHom h).toRingHom

/-- Two morphisms between subalgebras are equal if they agree on underlying elements. -/
private lemma hom_ext_of_coe_eq {j k : StageSubalgebra F P}
    {f g : CommRingCat.of (sub j) ⟶ CommRingCat.of (sub k)}
    (h : ∀ a : sub j, (f a : F.obj (stage k)) = g a) : f = g :=
  CommRingCat.hom_ext (RingHom.ext fun a ↦ Subtype.ext (h a))

/-- The transition map at a reflexive inequality is the identity. -/
lemma inclusionHom_rfl (j : StageSubalgebra F P) : inclusionHom (le_refl j) = 𝟙 _ := by
  refine hom_ext_of_coe_eq fun a ↦ ?_
  simp [inclusionHom]

/-- The transition map at a composite inequality is the composite of the transition maps. -/
lemma inclusionHom_trans {j k l : StageSubalgebra F P} (h : j ≤ k) (h' : k ≤ l) :
    inclusionHom (h.trans h') = inclusionHom h ≫ inclusionHom h' := by
  refine hom_ext_of_coe_eq fun a ↦ ?_
  change (inclusionAlgHom (h.trans h') a : F.obj (stage l)) =
    (inclusionAlgHom h' (inclusionAlgHom h a) : F.obj (stage l))
  rw [inclusionAlgHom_coe, inclusionAlgHom_coe, inclusionAlgHom_coe,
    Subsingleton.elim (homOfLE (le_stage (h.trans h')))
      (homOfLE (le_stage h) ≫ homOfLE (le_stage h')), F.map_comp]
  rfl

/-- The diagram of distinguished subalgebras over the index of pairs. -/
def ringDiagram (F : K ⥤ CommRingCat.{u}) (P : ∀ k : K, Subalgebra ℤ (F.obj k) → Prop) :
    StageSubalgebra F P ⥤ CommRingCat.{u} where
  obj j := CommRingCat.of (sub j)
  map {_ _} u := inclusionHom (leOfHom u)
  map_id j := inclusionHom_rfl j
  map_comp {_ _ _} u v := inclusionHom_trans (leOfHom u) (leOfHom v)

/-- The object of `ringDiagram F P` at a pair is its distinguished subalgebra. -/
@[simp]
lemma ringDiagram_obj (j : StageSubalgebra F P) :
    (ringDiagram F P).obj j = CommRingCat.of (sub j) := rfl

/-- The morphism of `ringDiagram F P` along `u` is the transition map of subalgebras. -/
@[simp]
lemma ringDiagram_map {j k : StageSubalgebra F P} (u : j ⟶ k) :
    (ringDiagram F P).map u = inclusionHom (leOfHom u) := rfl

/-- The inequality of pairs underlying a morphism of the opposite preorder. -/
lemma le_of_dual_hom {j k : (StageSubalgebra F P)ᵒᵈ} (u : j ⟶ k) :
    OrderDual.ofDual k ≤ OrderDual.ofDual j := leOfHom u

/-- The inverse system of spectra of the distinguished subalgebras over the opposite of the index of
pairs. -/
noncomputable abbrev specDiagram (F : K ⥤ CommRingCat.{u})
    (P : ∀ k : K, Subalgebra ℤ (F.obj k) → Prop) :
    (StageSubalgebra F P)ᵒᵈ ⥤ Scheme.{u} where
  obj j := Spec (CommRingCat.of (sub (OrderDual.ofDual j)))
  map {_ _} u := Spec.map (inclusionHom (le_of_dual_hom u))
  map_id j := (congrArg Spec.map (inclusionHom_rfl (OrderDual.ofDual j))).trans (Spec.map_id _)
  map_comp {_ _ _} u v :=
    (congrArg Spec.map (inclusionHom_trans (le_of_dual_hom v) (le_of_dual_hom u))).trans
      (Spec.map_comp _ _)

/-- The object of `specDiagram F P` at a pair is the spectrum of its distinguished subalgebra. -/
@[simp]
lemma specDiagram_obj (j : (StageSubalgebra F P)ᵒᵈ) :
    (specDiagram F P).obj j = Spec (CommRingCat.of (sub (OrderDual.ofDual j))) := rfl

/-- The morphism of `specDiagram F P` along `u` is the spectrum of the transition map of
subalgebras. -/
@[simp]
lemma specDiagram_map {j k : (StageSubalgebra F P)ᵒᵈ} (u : j ⟶ k) :
    (specDiagram F P).map u = Spec.map (inclusionHom (le_of_dual_hom u)) := rfl

/-- Every transition morphism of `specDiagram F P` is affine. -/
instance isAffineHom_specDiagram_map {j k : (StageSubalgebra F P)ᵒᵈ} (u : j ⟶ k) :
    IsAffineHom ((specDiagram F P).map u) :=
  inferInstanceAs (IsAffineHom (Spec.map (inclusionHom (le_of_dual_hom u))))

end DCAG.StageSubalgebra

namespace DCAG.StageSubalgebra

variable {K : Type u} [Preorder K] (F : K ⥤ CommRingCat.{u}) {n : ℕ}
  (r : ∀ k : K, Fin n → F.obj k)
  (hft : ∀ (k : K) (l : Fin n), Algebra.FiniteType ℤ (Localization.Away (r k l)))

include hft

/-- Every stage has a charted subalgebra. -/
private lemma exists_isChartedSubalgebra (k : K) :
    ∃ A : Subalgebra ℤ (F.obj k), IsChartedSubalgebra A (r k) :=
  (exists_isChartedSubalgebra_ge (r k) (hft k) ⊥ Subalgebra.fg_bot).imp fun _ h ↦ h.1

/-- The index of pairs is nonempty for charted subalgebras. -/
lemma nonempty_isChartedSubalgebra [Nonempty K] :
    Nonempty (StageSubalgebra F fun k A ↦ IsChartedSubalgebra A (r k)) :=
  nonempty (exists_isChartedSubalgebra F r hft)

/-- The projection to the stages is cofinal for charted subalgebras. -/
lemma exists_le_proj_isChartedSubalgebra (k : K) :
    ∃ j : StageSubalgebra F fun k A ↦ IsChartedSubalgebra A (r k), k ≤ proj j :=
  exists_le_proj (exists_isChartedSubalgebra F r hft) k

/-- The index of pairs is directed for charted subalgebras. -/
lemma isDirected_isChartedSubalgebra [IsDirected K (· ≤ ·)] :
    IsDirected (StageSubalgebra F fun k A ↦ IsChartedSubalgebra A (r k)) (· ≤ ·) :=
  isDirected (fun _ _ h ↦ h.fg) fun k C hC ↦ exists_isChartedSubalgebra_ge (r k) (hft k) C hC

end DCAG.StageSubalgebra

namespace AlgebraicGeometry

variable {J : Type w} [Category.{v} J] (D : J ⥤ Scheme.{u}) (V : ∀ j, (D.obj j).Opens)
  (hV : ∀ ⦃j k : J⦄ (f : j ⟶ k), D.map f ⁻¹ᵁ V k = V j)

/-- The natural transformation from the subdiagram cut out by a compatible family of opens `V` to
`D`, whose component at `j` is the inclusion `(V j).ι` of `V j` into `D.obj j`. -/
noncomputable def compatibleOpensInclusion : compatibleOpensDiagram D V hV ⟶ D where
  app j := (V j).ι
  naturality {_ _} f := Scheme.Hom.resLE_comp_ι (D.map f) (hV f).ge

/-- The component of `compatibleOpensInclusion D V hV` at `j` is the inclusion `(V j).ι`. -/
@[simp]
lemma compatibleOpensInclusion_app (j : J) :
    (compatibleOpensInclusion D V hV).app j = (V j).ι := rfl

/-- Each component of `compatibleOpensInclusion D V hV` is an open immersion. -/
instance isOpenImmersion_compatibleOpensInclusion_app (j : J) :
    IsOpenImmersion ((compatibleOpensInclusion D V hV).app j) :=
  inferInstanceAs (IsOpenImmersion (V j).ι)

/-- The image of a component of the inclusion is the member of the family. -/
lemma opensRange_compatibleOpensInclusion_app (j : J) :
    ((compatibleOpensInclusion D V hV).app j).opensRange = V j :=
  Scheme.Opens.opensRange_ι (V j)

/-- For `u : j ⟶ k`, the inverse image along `D.map u` of the image of the component of
`compatibleOpensInclusion D V hV` at `k` is the image of its component at `j`. -/
lemma preimage_opensRange_compatibleOpensInclusion ⦃j k : J⦄ (u : j ⟶ k) :
    D.map u ⁻¹ᵁ ((compatibleOpensInclusion D V hV).app k).opensRange =
      ((compatibleOpensInclusion D V hV).app j).opensRange := by
  rw [opensRange_compatibleOpensInclusion_app, opensRange_compatibleOpensInclusion_app]
  exact hV u

end AlgebraicGeometry

namespace DCAG.StageSubalgebra

variable {K : Type u} [Preorder K] {F : K ⥤ CommRingCat.{u}}
  {P : ∀ k : K, Subalgebra ℤ (F.obj k) → Prop}

/-- The inclusion of a subalgebra into a later one, followed by the inclusion into the ring at the
later stage, is the inclusion into the ring at the earlier stage followed by the transition. -/
lemma inclusionHom_comp_val {j k : StageSubalgebra F P} (h : j ≤ k) :
    CommRingCat.ofHom ((sub j).val : sub j →+* F.obj (stage j)) ≫
        F.map (homOfLE (le_stage h)) =
      inclusionHom h ≫ CommRingCat.ofHom ((sub k).val : sub k →+* F.obj (stage k)) := by
  apply CommRingCat.hom_ext
  refine RingHom.ext fun a ↦ ?_
  change F.map (homOfLE (le_stage h)) (a : F.obj (stage j)) =
    ((inclusionAlgHom h a : sub k) : F.obj (stage k))
  rw [inclusionAlgHom_coe]

/-- The system of models of the overlap, reindexed onto the pairs of a stage and a distinguished
subalgebra. -/
noncomputable abbrev overlapDiagram (Dw : Kᵒᵈ ⥤ Scheme.{u})
    (P : ∀ k : K, Subalgebra ℤ (F.obj k) → Prop) :
    (StageSubalgebra F P)ᵒᵈ ⥤ Scheme.{u} :=
  (proj (F := F) (P := P)).monotone.dual.functor ⋙ Dw

variable {Dw : Kᵒᵈ ⥤ Scheme.{u}}

/-- The morphisms `W_k ⟶ Spec B_k ⟶ Spec A` from the overlap to the spectra of the distinguished
subalgebras. -/
noncomputable def specLeg
    (γ : ∀ k : K, Dw.obj (OrderDual.toDual k) ⟶ Spec (CommRingCat.of (F.obj k)))
    (hγ : ∀ {k k' : K} (h : k ≤ k'),
      Dw.map (homOfLE (OrderDual.toDual_le_toDual.mpr h)) ≫ γ k =
        γ k' ≫ Spec.map (F.map (homOfLE h))) :
    overlapDiagram Dw P ⟶ specDiagram F P where
  app j := γ (stage (OrderDual.ofDual j)) ≫ Spec.map (CommRingCat.ofHom
    ((sub (OrderDual.ofDual j)).val : sub (OrderDual.ofDual j) →+*
      F.obj (stage (OrderDual.ofDual j))))
  naturality {j k} u := by
    have hu : OrderDual.ofDual k ≤ OrderDual.ofDual j := leOfHom u
    have key : Dw.map (homOfLE (OrderDual.toDual_le_toDual.mpr (le_stage hu))) ≫
        (γ (stage (OrderDual.ofDual k)) ≫ Spec.map (CommRingCat.ofHom
          ((sub (OrderDual.ofDual k)).val : sub (OrderDual.ofDual k) →+*
            F.obj (stage (OrderDual.ofDual k))))) =
        (γ (stage (OrderDual.ofDual j)) ≫ Spec.map (CommRingCat.ofHom
          ((sub (OrderDual.ofDual j)).val : sub (OrderDual.ofDual j) →+*
            F.obj (stage (OrderDual.ofDual j))))) ≫ Spec.map (inclusionHom hu) := by
      rw [← Category.assoc, hγ (le_stage hu), Category.assoc, Category.assoc,
        ← Spec.map_comp, ← Spec.map_comp, ← inclusionHom_comp_val hu]
    exact key

/-- The component of `specLeg` at a pair is the given morphism at its stage followed by the spectrum
of the inclusion of the subalgebra. -/
@[simp]
lemma specLeg_app (γ : ∀ k : K, Dw.obj (OrderDual.toDual k) ⟶ Spec (CommRingCat.of (F.obj k)))
    (hγ : ∀ {k k' : K} (h : k ≤ k'),
      Dw.map (homOfLE (OrderDual.toDual_le_toDual.mpr h)) ≫ γ k =
        γ k' ≫ Spec.map (F.map (homOfLE h)))
    (j : (StageSubalgebra F P)ᵒᵈ) :
    (specLeg (Dw := Dw) (P := P) γ hγ).app j = γ (stage (OrderDual.ofDual j)) ≫
      Spec.map (CommRingCat.ofHom ((sub (OrderDual.ofDual j)).val :
        sub (OrderDual.ofDual j) →+* F.obj (stage (OrderDual.ofDual j)))) := rfl

/-! ### The images of the legs -/

section Charted

variable {n : ℕ} (b : ∀ k : K, Fin n → F.obj k)

/-- The subalgebra is charted by the family at its stage. -/
def ChartedAt (k : K) (A : Subalgebra ℤ (F.obj k)) : Prop := IsChartedSubalgebra A (b k)

/-- The charted condition carried by a pair of the index. -/
lemma isChartedSubalgebra_sub (j : StageSubalgebra F (ChartedAt b)) :
    IsChartedSubalgebra (sub j) (b (stage j)) := j.2.2

/-- Each component of `specLeg` is an open immersion. -/
lemma isOpenImmersion_specLeg_app
    (γ : ∀ k : K, Dw.obj (OrderDual.toDual k) ⟶ Spec (CommRingCat.of (F.obj k)))
    [∀ k : K, IsOpenImmersion (γ k)]
    (hγ : ∀ {k k' : K} (h : k ≤ k'),
      Dw.map (homOfLE (OrderDual.toDual_le_toDual.mpr h)) ≫ γ k =
        γ k' ≫ Spec.map (F.map (homOfLE h)))
    (hrU : ∀ (k : K) (l : Fin n),
      (PrimeSpectrum.basicOpen (b k l) : (Spec (CommRingCat.of (F.obj k))).Opens) ≤
        (γ k).opensRange)
    (hcover : ∀ k : K, (γ k).opensRange ≤
      ⨆ l, (PrimeSpectrum.basicOpen (b k l) : (Spec (CommRingCat.of (F.obj k))).Opens))
    (j : (StageSubalgebra F (ChartedAt b))ᵒᵈ) :
    IsOpenImmersion ((specLeg (Dw := Dw) (P := ChartedAt b) γ hγ).app j) :=
  (isChartedSubalgebra_sub b (OrderDual.ofDual j)).isOpenImmersion_comp_SpecMap_val
    (f := γ (stage (OrderDual.ofDual j))) (hrU _) (hcover _)

/-- The image of a component of `specLeg` is the union of the standard opens of the charting
family. -/
lemma opensRange_specLeg_app
    (γ : ∀ k : K, Dw.obj (OrderDual.toDual k) ⟶ Spec (CommRingCat.of (F.obj k)))
    [∀ k : K, IsOpenImmersion (γ k)]
    (hγ : ∀ {k k' : K} (h : k ≤ k'),
      Dw.map (homOfLE (OrderDual.toDual_le_toDual.mpr h)) ≫ γ k =
        γ k' ≫ Spec.map (F.map (homOfLE h)))
    (hrU : ∀ (k : K) (l : Fin n),
      (PrimeSpectrum.basicOpen (b k l) : (Spec (CommRingCat.of (F.obj k))).Opens) ≤
        (γ k).opensRange)
    (hcover : ∀ k : K, (γ k).opensRange ≤
      ⨆ l, (PrimeSpectrum.basicOpen (b k l) : (Spec (CommRingCat.of (F.obj k))).Opens))
    (j : (StageSubalgebra F (ChartedAt b))ᵒᵈ) :
    haveI := isOpenImmersion_specLeg_app b γ hγ hrU hcover j
    ((specLeg (Dw := Dw) (P := ChartedAt b) γ hγ).app j).opensRange =
      (⨆ l, PrimeSpectrum.basicOpen (⟨b (stage (OrderDual.ofDual j)) l,
          (isChartedSubalgebra_sub b (OrderDual.ofDual j)).mem l⟩ :
            sub (OrderDual.ofDual j)) :
        (Spec (CommRingCat.of (sub (OrderDual.ofDual j)))).Opens) :=
  (isChartedSubalgebra_sub b (OrderDual.ofDual j)).opensRange_comp_SpecMap_val
    (f := γ (stage (OrderDual.ofDual j))) (hrU _) (hcover _)

/-- The images of the components of `specLeg` are the inverse images of one another. -/
lemma preimage_opensRange_specLeg
    (γ : ∀ k : K, Dw.obj (OrderDual.toDual k) ⟶ Spec (CommRingCat.of (F.obj k)))
    [∀ k : K, IsOpenImmersion (γ k)]
    (hγ : ∀ {k k' : K} (h : k ≤ k'),
      Dw.map (homOfLE (OrderDual.toDual_le_toDual.mpr h)) ≫ γ k =
        γ k' ≫ Spec.map (F.map (homOfLE h)))
    (hrU : ∀ (k : K) (l : Fin n),
      (PrimeSpectrum.basicOpen (b k l) : (Spec (CommRingCat.of (F.obj k))).Opens) ≤
        (γ k).opensRange)
    (hcover : ∀ k : K, (γ k).opensRange ≤
      ⨆ l, (PrimeSpectrum.basicOpen (b k l) : (Spec (CommRingCat.of (F.obj k))).Opens))
    (hb : ∀ {k k' : K} (h : k ≤ k') (l : Fin n), F.map (homOfLE h) (b k l) = b k' l)
    ⦃j k : (StageSubalgebra F (ChartedAt b))ᵒᵈ⦄ (u : j ⟶ k) :
    haveI := isOpenImmersion_specLeg_app b γ hγ hrU hcover j
    haveI := isOpenImmersion_specLeg_app b γ hγ hrU hcover k
    (specDiagram F (ChartedAt b)).map u ⁻¹ᵁ
        ((specLeg (Dw := Dw) (P := ChartedAt b) γ hγ).app k).opensRange =
      ((specLeg (Dw := Dw) (P := ChartedAt b) γ hγ).app j).opensRange := by
  have hu : OrderDual.ofDual k ≤ OrderDual.ofDual j := leOfHom u
  have hij := isOpenImmersion_specLeg_app b γ hγ hrU hcover j
  have hik := isOpenImmersion_specLeg_app b γ hγ hrU hcover k
  rw [opensRange_specLeg_app b γ hγ hrU hcover j, opensRange_specLeg_app b γ hγ hrU hcover k,
    specDiagram_map, SpecMap_preimage_iSup_basicOpen]
  refine iSup_congr fun l ↦ congrArg PrimeSpectrum.basicOpen (Subtype.ext ?_)
  change ((inclusionAlgHom hu ⟨b (stage (OrderDual.ofDual k)) l,
    (isChartedSubalgebra_sub b (OrderDual.ofDual k)).mem l⟩ :
      sub (OrderDual.ofDual j)) : F.obj (stage (OrderDual.ofDual j))) = _
  rw [inclusionAlgHom_coe]
  exact hb (le_stage hu) l

end Charted

/-! ### The first leg over the same index -/

section FirstLeg

variable {Dv : Kᵒᵈ ⥤ Scheme.{u}}

/-- The inclusion of a compatible family of opens, reindexed along the projection of the pairs to
the stages. -/
noncomputable def openInclusionLeg (V : ∀ a, (Dv.obj a).Opens)
    (hV : ∀ ⦃a a' : Kᵒᵈ⦄ (v : a ⟶ a'), Dv.map v ⁻¹ᵁ V a' = V a)
    (P : ∀ k : K, Subalgebra ℤ (F.obj k) → Prop) :
    overlapDiagram (compatibleOpensDiagram Dv V hV) P ⟶ overlapDiagram Dv P :=
  Functor.whiskerLeft (proj (F := F) (P := P)).monotone.dual.functor
    (compatibleOpensInclusion Dv V hV)

/-- The component of `openInclusionLeg` at a pair is the inclusion of the open at its stage. -/
@[simp]
lemma openInclusionLeg_app (V : ∀ a, (Dv.obj a).Opens)
    (hV : ∀ ⦃a a' : Kᵒᵈ⦄ (v : a ⟶ a'), Dv.map v ⁻¹ᵁ V a' = V a)
    (P : ∀ k : K, Subalgebra ℤ (F.obj k) → Prop) (j : (StageSubalgebra F P)ᵒᵈ) :
    (openInclusionLeg V hV P).app j =
      (V (OrderDual.toDual (stage (OrderDual.ofDual j)))).ι := rfl

/-- Each component of `openInclusionLeg` is an open immersion. -/
instance isOpenImmersion_openInclusionLeg_app (V : ∀ a, (Dv.obj a).Opens)
    (hV : ∀ ⦃a a' : Kᵒᵈ⦄ (v : a ⟶ a'), Dv.map v ⁻¹ᵁ V a' = V a)
    (P : ∀ k : K, Subalgebra ℤ (F.obj k) → Prop) (j : (StageSubalgebra F P)ᵒᵈ) :
    IsOpenImmersion ((openInclusionLeg V hV P).app j) :=
  inferInstanceAs (IsOpenImmersion (V (OrderDual.toDual (stage (OrderDual.ofDual j)))).ι)

/-- The images of the components of `openInclusionLeg` are the inverse images of one another. -/
lemma preimage_opensRange_openInclusionLeg (V : ∀ a, (Dv.obj a).Opens)
    (hV : ∀ ⦃a a' : Kᵒᵈ⦄ (v : a ⟶ a'), Dv.map v ⁻¹ᵁ V a' = V a)
    (P : ∀ k : K, Subalgebra ℤ (F.obj k) → Prop)
    ⦃j k : (StageSubalgebra F P)ᵒᵈ⦄ (u : j ⟶ k) :
    (overlapDiagram Dv P).map u ⁻¹ᵁ ((openInclusionLeg V hV P).app k).opensRange =
      ((openInclusionLeg V hV P).app j).opensRange :=
  preimage_opensRange_compatibleOpensInclusion Dv V hV
    ((proj (F := F) (P := P)).monotone.dual.functor.map u)

end FirstLeg

end DCAG.StageSubalgebra

namespace DCAG

/-- The canonical functor from a preorder `K` to the opposite of its order dual, sending `k` to
`op (OrderDual.toDual k)`. -/
def preorderToOpDual (K : Type u) [Preorder K] : K ⥤ (Kᵒᵈ)ᵒᵖ where
  obj k := op (OrderDual.toDual k)
  map {_ _} u := (homOfLE (OrderDual.toDual_le_toDual.mpr (leOfHom u))).op
  map_id _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  map_comp _ _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- The functor `preorderToOpDual K` sends `k` to `op (OrderDual.toDual k)`. -/
@[simp]
lemma preorderToOpDual_obj {K : Type u} [Preorder K] (k : K) :
    (preorderToOpDual K).obj k = op (OrderDual.toDual k) := rfl

namespace StageSubalgebra

variable {K : Type u} [Preorder K] {F : K ⥤ CommRingCat.{u}}
  {P : ∀ k : K, Subalgebra ℤ (F.obj k) → Prop} {B : CommRingCat.{u}}
  (τ : F ⟶ (Functor.const K).obj B)

/-- The cocone of distinguished subalgebras over the ring to which the stages converge. -/
def ringCocone : Cocone (ringDiagram F P) where
  pt := B
  ι.app j := CommRingCat.ofHom ((sub j).val : sub j →+* F.obj (stage j)) ≫ τ.app (stage j)
  ι.naturality {j k} u := by
    have h : j ≤ k := leOfHom u
    have hτ : F.map (homOfLE (le_stage h)) ≫ τ.app (stage k) = τ.app (stage j) := by simp
    have key : inclusionHom h ≫ (CommRingCat.ofHom ((sub k).val : sub k →+* F.obj (stage k)) ≫
        τ.app (stage k)) =
        CommRingCat.ofHom ((sub j).val : sub j →+* F.obj (stage j)) ≫ τ.app (stage j) := by
      rw [← Category.assoc, ← inclusionHom_comp_val h, Category.assoc, hτ]
    simpa using key

/-- The leg of `ringCocone τ` at `j` is the inclusion of `sub j` into the ring at `stage j`,
followed by `τ.app (stage j)`. -/
@[simp]
lemma ringCocone_ι_app (j : StageSubalgebra F P) :
    (ringCocone (P := P) τ).ι.app j =
      CommRingCat.ofHom ((sub j).val : sub j →+* F.obj (stage j)) ≫ τ.app (stage j) := rfl

/-- If the distinguished subalgebras are finitely generated and cofinal and `B` is the filtered
colimit of the rings at the stages, then `ringCocone τ` is a colimit cocone. -/
lemma nonempty_isColimit_ringCocone [Nonempty K] [IsDirected K (· ≤ ·)]
    (hfg : ∀ (k : K) (A : Subalgebra ℤ (F.obj k)), P k A → A.FG)
    (hcof : ∀ (k : K) (C : Subalgebra ℤ (F.obj k)), C.FG → ∃ A, P k A ∧ C ≤ A)
    (hsurj : ∀ x : B, ∃ (k : K) (y : F.obj k), τ.app k y = x)
    (hsep : ∀ (k : K) (y z : F.obj k), τ.app k y = τ.app k z →
      ∃ (k' : K) (v : k ⟶ k'), F.map v y = F.map v z) :
    Nonempty (IsColimit (ringCocone (P := P) τ)) := by
  classical
  have hne : Nonempty (StageSubalgebra F P) :=
    nonempty fun k ↦ (hcof k ⊥ Subalgebra.fg_bot).imp fun _ h ↦ h.1
  have hdir : IsDirected (StageSubalgebra F P) (· ≤ ·) := isDirected hfg hcof
  have : ReflectsFilteredColimits (forget CommRingCat) :=
    ⟨fun _ ↦ reflectsColimitsOfShape_of_reflectsIsomorphisms⟩
  refine ReflectsColimit.reflects (F := forget CommRingCat)
    (Types.FilteredColimit.isColimitOf' (ringDiagram F P ⋙ forget CommRingCat)
      ((forget CommRingCat).mapCocone (ringCocone (P := P) τ)) (fun x ↦ ?_) (fun j a a' h ↦ ?_))
  · obtain ⟨k, y, hy⟩ := hsurj x
    have hfgy : (Algebra.adjoin ℤ ({y} : Set (F.obj k))).FG := by
      simpa using Subalgebra.fg_adjoin_finset ({y} : Finset (F.obj k))
    obtain ⟨A, hA, hyA⟩ := hcof k _ hfgy
    exact ⟨⟨k, A, hA⟩, ⟨y, hyA (Algebra.subset_adjoin (by simp))⟩, hy.symm⟩
  · have h' : τ.app (stage j) ((sub j).val a) = τ.app (stage j) ((sub j).val a') := h
    obtain ⟨k', v, hv⟩ := hsep (stage j) ((sub j).val a) ((sub j).val a') h'
    obtain ⟨A', hA', hle⟩ := hcof k' (transport (leOfHom v) (sub j))
      ((hfg _ _ j.2.2).map _)
    have hjk : j ≤ (⟨k', A', hA'⟩ : StageSubalgebra F P) := ⟨leOfHom v, hle⟩
    have key : ∀ x : sub j, (inclusionAlgHom hjk x).1 = F.map v x.1 := fun x ↦
      congrArg (fun w ↦ (F.map w).hom x.1) (Subsingleton.elim (homOfLE (le_stage hjk)) v)
    exact ⟨⟨k', A', hA'⟩, homOfLE hjk,
      Subtype.ext ((key a).trans (hv.trans (key a').symm))⟩

end StageSubalgebra

end DCAG
