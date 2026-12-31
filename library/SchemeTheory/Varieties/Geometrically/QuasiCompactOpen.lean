/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/QuasiCompactOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.FieldTheory.KrullTopology
public import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-compact opens after an algebraic field extension

The spectrum of an algebraic extension `K` of a field `k` is the limit of the spectra of its finite
subextensions. A quasi-compact open of the base change of a `k`-scheme to `K` is therefore the
preimage of an open of the base change to a finite subextension.

## Main results

* `AlgebraicGeometry.exists_finite_subextension_descending_isCompact_open`: the statement above.

## References

* [Stacks Project, Tag 04KU](https://stacks.math.columbia.edu/tag/04KU)
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

universe u

/-- The finite subextensions of a field extension, ordered by inclusion. -/
private abbrev FiniteSubextension (k K : Type u) [Field k] [Field K] [Algebra k K] :=
  {E : IntermediateField k K // FiniteDimensional k E}

section FiniteSubextension

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

private instance : Nonempty (FiniteSubextension k K) := ⟨⊥, inferInstance⟩

private instance : IsDirectedOrder (FiniteSubextension k K) where
  directed A B :=
    have := A.2
    have := B.2
    ⟨⟨A.1 ⊔ B.1, inferInstance⟩, (le_sup_left : A.1 ≤ A.1 ⊔ B.1), (le_sup_right : B.1 ≤ A.1 ⊔ B.1)⟩

/-- The finite subextensions of a field extension, as a diagram of rings. -/
private def finiteSubextensionDiagram : FiniteSubextension k K ⥤ CommRingCat.{u} where
  obj E := .of E.1
  map f := CommRingCat.ofHom (IntermediateField.inclusion (leOfHom f)).toRingHom

/-- The inclusions of the finite subextensions in the whole extension. -/
private def finiteSubextensionCocone : Cocone (finiteSubextensionDiagram k K) where
  pt := .of K
  ι.app E := CommRingCat.ofHom E.1.val.toRingHom

/-- An algebraic extension is the colimit of its finite subextensions. -/
private def isColimitFiniteSubextensionCocone [Algebra.IsAlgebraic k K] :
    IsColimit (finiteSubextensionCocone k K) := by
  have := reflectsColimitsOfShape_of_reflectsIsomorphisms (J := FiniteSubextension k K)
    (G := forget CommRingCat.{u})
  refine isColimitOfReflects (forget CommRingCat)
    (Types.FilteredColimit.isColimitOf' (F := finiteSubextensionDiagram k K ⋙ forget _) _ ?_ ?_)
  · intro (x : K)
    exact ⟨⟨IntermediateField.adjoin k {x},
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)⟩,
      ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩, rfl⟩
  · exact fun E x y h ↦ ⟨E, 𝟙 E, congrArg _ (Subtype.ext h)⟩

/-- The structure morphisms of the spectra of the finite subextensions. -/
private def specFiniteSubextensionToBase :
    (finiteSubextensionDiagram k K).op ⋙ Scheme.Spec ⟶ (Functor.const _).obj (Spec (.of k)) where
  app E := Spec.map (CommRingCat.ofHom (algebraMap k E.unop.1))
  naturality _ _ _ := (Spec.map_comp _ _).symm

/-- The spectrum of a field extension of `k` as a cone, over `Spec k`, over the spectra of its
finite subextensions. -/
private def specFiniteSubextensionCone :
    Cone (Over.lift _ (specFiniteSubextensionToBase k K)) :=
  Over.liftCone _ (specFiniteSubextensionToBase k K)
    (Scheme.Spec.mapCone (finiteSubextensionCocone k K).op)
    (Spec.map (CommRingCat.ofHom (algebraMap k K))) fun _ ↦ (Spec.map_comp _ _).symm

/-- The spectrum of an algebraic extension of `k` is the limit, over `Spec k`, of the spectra of its
finite subextensions. -/
private def isLimitSpecFiniteSubextensionCone [Algebra.IsAlgebraic k K] :
    IsLimit (specFiniteSubextensionCone k K) :=
  Over.isLimitLiftCone _ _ _ _ _
    (isLimitOfPreserves Scheme.Spec (isColimitFiniteSubextensionCocone k K).op)

end FiniteSubextension

/-- The transition morphisms between the base changes of `f` to the finite subextensions are
affine. -/
private lemma isAffineHom_pullback_map {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {i j : (FiniteSubextension k K)ᵒᵖ} (g : i ⟶ j) :
    IsAffineHom ((Over.lift _ (specFiniteSubextensionToBase k K) ⋙ Over.pullback f ⋙
      Over.forget X).map g) := by
  let D := Over.lift _ (specFiniteSubextensionToBase k K)
  have h (l) : IsAffineHom (pullback.snd (D.obj l).hom f) :=
    have : IsAffineHom (D.obj l).hom := inferInstanceAs (IsAffineHom (Spec.map _))
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) this
  have hg : ((Over.pullback f).map (D.map g)).left ≫ pullback.snd (D.obj j).hom f =
      pullback.snd (D.obj i).hom f := pullback.lift_snd _ _ _
  have : IsAffineHom (((Over.pullback f).map (D.map g)).left ≫ pullback.snd (D.obj j).hom f) :=
    hg ▸ h i
  exact IsAffineHom.of_comp ((Over.pullback f).map (D.map g)).left (pullback.snd (D.obj j).hom f)

/-- Let `K/k` be an algebraic extension, `X` a scheme over `k` and `V` a quasi-compact open of
`X ×ₖ Spec K`. There are a finite subextension `E` and a quasi-compact open `V'` of `X ×ₖ Spec E`
such that `V` is the preimage of `V'`. -/
@[stacks 04KU "part (1)"]
theorem exists_finite_subextension_descending_isCompact_open
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    (V : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).Opens) (hV : IsCompact V.1) :
    ∃ (E : IntermediateField k K) (_ : FiniteDimensional k E)
      (V' : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E)))).Opens),
      IsCompact V'.1 ∧
        ∃ p : pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶
            pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E))),
          p ≫ pullback.fst f _ = pullback.fst f _ ∧
          p ≫ pullback.snd f _ = pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom E.val) ∧
          V = p ⁻¹ᵁ V' := by
  have : IsConnected (FiniteSubextension k K)ᵒᵖ := IsCofiltered.isConnected _
  let c := (Over.pullback f ⋙ Over.forget X).mapCone (specFiniteSubextensionCone k K)
  have hc : IsLimit c := isLimitOfPreserves (Over.forget X)
    (isLimitOfPreserves (Over.pullback f) (isLimitSpecFiniteSubextensionCone k K))
  let eK : pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≅ c.pt := pullbackSymmetry _ _
  have (i j : (FiniteSubextension k K)ᵒᵖ) (g : i ⟶ j) := isAffineHom_pullback_map f g
  obtain ⟨i, W, hW, hWV⟩ := exists_preimage_eq _ c hc (eK.inv ⁻¹ᵁ V)
    (eK.inv.homeomorph.isCompact_preimage.mpr hV)
  let E := i.unop.1
  let gK := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let g := Spec.map (CommRingCat.ofHom (algebraMap k E))
  let eE : pullback f g ≅ pullback g f := pullbackSymmetry _ _
  let p : pullback f gK ⟶ pullback f g :=
    pullback.map _ _ _ _ (𝟙 X) (Spec.map (CommRingCat.ofHom E.val.toRingHom)) (𝟙 _) (by simp)
      (((Category.comp_id _).trans
        (congrArg Spec.map (CommRingCat.ofHom_comp (algebraMap k E) E.val.toRingHom))).trans
        (Spec.map_comp _ _))
  let q : pullback gK f ⟶ pullback g f := c.π.app i
  have hfst : q ≫ pullback.fst g f =
      pullback.fst gK f ≫ Spec.map (CommRingCat.ofHom E.val.toRingHom) := pullback.lift_fst _ _ _
  have hsnd : q ≫ pullback.snd g f = pullback.snd gK f := pullback.lift_snd _ _ _
  have hp : p ≫ eE.hom = (pullbackSymmetry f gK).hom ≫ q := by
    apply pullback.hom_ext <;> simp [p, eE, hfst, hsnd]
  refine ⟨E, i.unop.2, eE.hom ⁻¹ᵁ W, eE.hom.homeomorph.isCompact_preimage.mpr hW, p,
    (pullback.lift_fst _ _ _).trans (Category.comp_id _), pullback.lift_snd _ _ _, ?_⟩
  calc
    V = (eK.hom ≫ eK.inv) ⁻¹ᵁ V := by rw [Iso.hom_inv_id, Scheme.Hom.id_preimage]
    _ = eK.hom ⁻¹ᵁ (c.π.app i ⁻¹ᵁ W) := congrArg (eK.hom ⁻¹ᵁ ·) hWV.symm
    _ = (p ≫ eE.hom) ⁻¹ᵁ W := congrArg (· ⁻¹ᵁ W) hp.symm

end AlgebraicGeometry
