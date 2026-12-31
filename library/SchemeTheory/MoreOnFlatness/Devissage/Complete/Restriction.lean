/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.Devissage.Complete.Transport

/-!
# Fibres and supports on open subschemes

Let $f : X → S$ be a morphism, let $V ⊆ S$ and $U ⊆ f^{-1}(V)$ be open and let $F$ be a module of
finite type on $X$. The fibres of the restriction $U → V$ and the supports of $F$ on them are open
subspaces of those of $f$.

## Main definitions

* `AlgebraicGeometry.restrictedFiberHomeo`: a fibre of the restriction as a subspace of the fibre of
  $f$

## Main results

* `AlgebraicGeometry.geometricallyIrreducible_resLE`: a surjective restriction of a geometrically
  irreducible morphism is geometrically irreducible
* `AlgebraicGeometry.supp_restrict`: the support of the restriction of a module
* `AlgebraicGeometry.exists_isOpenEmbedding_fiber`,
  `AlgebraicGeometry.exists_isOpenEmbedding_supp_fiber`: a fibre of the restriction and the support
  on it are open in the fibre of $f$ and in the support on it
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

section ResLE

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A surjective restriction of a geometrically irreducible morphism to open subschemes is
geometrically irreducible. -/
lemma geometricallyIrreducible_resLE [GeometricallyIrreducible f] (V : S.Opens) (U : X.Opens)
    (hUV : U ≤ f ⁻¹ᵁ V) [Surjective (f.resLE V U hUV)] :
    GeometricallyIrreducible (f.resLE V U hUV) := by
  have : GeometricallyIrreducible (f ∣_ V) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (isPullback_morphismRestrict f V).flip inferInstance
  have : Surjective (X.homOfLE hUV ≫ f ∣_ V) := ‹Surjective (f.resLE V U hUV)›
  change GeometricallyIrreducible (X.homOfLE hUV ≫ f ∣_ V)
  infer_instance

end ResLE

section Restrict

variable {X : Scheme.{u}} (F : X.Modules) (U : X.Opens)

/-- The support of the restriction of a module of finite type to an open subscheme is the inverse
image of the support. -/
lemma supp_restrict [F.IsFiniteType] :
    SheafOfModules.supp (F.restrict U.ι) = U.ι ⁻¹' SheafOfModules.supp F := by
  ext p
  rw [SheafOfModules.mem_supp_iff_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F) p, DCAG.Modules.supp_pullback]

end Restrict

/-- The fibre over `s` of the restriction `U ⟶ V` of `f` is the space of the points of `U` in the
fibre of `f`. -/
def restrictedFiberHomeo {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens) (U : X.Opens)
    (hUV : U ≤ f ⁻¹ᵁ V) (s : V.toScheme) :
    (f.resLE V U hUV).fiber s ≃ₜ {p : f.fiber s.val // f.fiberι s.val p ∈ U} where
  toFun p := ⟨(f.fiberHomeo s.val).symm
    ⟨((f.resLE V U hUV).fiberι s p).val, by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact (Scheme.Hom.coe_resLE_apply f hUV ((f.resLE V U hUV).fiberι s p)).symm.trans
        (congrArg Subtype.val ((f.resLE V U hUV).fiberHomeo s p).property)⟩, by
    simpa only [Scheme.Hom.fiberι_fiberHomeo_symm] using
      ((f.resLE V U hUV).fiberι s p).2⟩
  invFun p := ((f.resLE V U hUV).fiberHomeo s).symm
    ⟨⟨f.fiberι s.val p, p.property⟩, by
      apply Subtype.ext
      simpa only [Scheme.Hom.coe_resLE_apply, Scheme.Hom.fiberHomeo_apply, Set.mem_preimage,
        Set.mem_singleton_iff] using (f.fiberHomeo s.val p).property⟩
  left_inv p := by
    apply ((f.resLE V U hUV).fiberι s).isEmbedding.injective
    exact (Scheme.Hom.fiberι_fiberHomeo_symm _ _ _).trans
      (Subtype.ext (Scheme.Hom.fiberι_fiberHomeo_symm _ _ _))
  right_inv p := by
    apply Subtype.ext
    apply (f.fiberι s.val).isEmbedding.injective
    simp only [Scheme.Hom.fiberι_fiberHomeo_symm]
  continuous_toFun := Continuous.subtype_mk ((f.fiberHomeo s.val).symm.continuous.comp
    ((continuous_subtype_val.comp ((f.resLE V U hUV).fiberι s).continuous).subtype_mk _)) _
  continuous_invFun := ((f.resLE V U hUV).fiberHomeo s).symm.continuous.comp
    ((((f.fiberι s.val).continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _)

/-- The fibre of the restriction `U ⟶ V` of `f` is an open subspace of the fibre of `f`, compatibly
with the maps to `X`. -/
lemma exists_isOpenEmbedding_fiber {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens) (U : X.Opens)
    (hUV : U ≤ f ⁻¹ᵁ V) (t : V.toScheme) {s : S} (hs : V.ι t = s) :
    ∃ k : (f.resLE V U hUV).fiber t → f.fiber s, Topology.IsOpenEmbedding k ∧
      ∀ p, f.fiberι s (k p) = U.ι ((f.resLE V U hUV).fiberι t p) := by
  subst hs
  let e := restrictedFiberHomeo f V U hUV t
  exact ⟨fun p ↦ (e p).1,
    (U.isOpen.preimage (f.fiberι (V.ι t)).continuous).isOpenEmbedding_subtypeVal.comp
    e.isOpenEmbedding,
    fun p ↦ Scheme.Hom.fiberι_fiberHomeo_symm f _ _⟩

/-- The support on the fibre of `U ⟶ V` of the inverse image of `F` on `U` is an open subspace of
the support of `F` on the fibre of `f`, compatibly with the maps to `X`. -/
lemma exists_isOpenEmbedding_supp_fiber {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    [F.IsFiniteType] (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) {F' : U.toScheme.Modules}
    [F'.IsFiniteType] (e : F' ≅ (Scheme.Modules.pullback U.ι).obj F) (t : V.toScheme) {s : S}
    (hs : V.ι t = s) :
    ∃ j : SheafOfModules.supp ((Scheme.Modules.pullback ((f.resLE V U hUV).fiberι t)).obj F') →
        SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F),
      Topology.IsOpenEmbedding j ∧
        ∀ p, f.fiberι s (j p).1 = U.ι ((f.resLE V U hUV).fiberι t p.1) := by
  obtain ⟨k, hk, hkι⟩ := exists_isOpenEmbedding_fiber f V U hUV t hs
  have h : SheafOfModules.supp ((Scheme.Modules.pullback ((f.resLE V U hUV).fiberι t)).obj F') =
      k ⁻¹' SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F) := by
    ext p
    simp only [DCAG.Modules.supp_pullback, SheafOfModules.supp_eq_of_iso e, Set.mem_preimage, hkι]
  exact ⟨_, (hk.restrictPreimage _).comp (Homeomorph.setCongr h).isOpenEmbedding, fun p ↦ hkι p.1⟩

end AlgebraicGeometry

end
