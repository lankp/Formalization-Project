/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/
GeometricComponentCountConstructible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux1
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux4
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Isomorphism
public import SchemeTheory.LimitsOfSchemes.FlatImageSystem
public import SchemeTheory.LimitsOfSchemes.ImageSystemComparison
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import Preliminaries.Topology.Constructible.MeetConstructible
public import Preliminaries.CommutativeAlgebra.Category.Ring.FiniteSubalgebras
public import Preliminaries.Topology.Noetherian.ConstructibleDichotomy
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GeometricComponentCountConstant
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Constructible

/-!
# Constructibility of the number of geometric irreducible components

The level sets of the number of geometric irreducible components of the fibres of a morphism of
finite presentation are locally constructible.

## Main results

* `AlgebraicGeometry.isLocallyConstructible_geometricIrreducibleComponentCount_fiber`: the number of
  geometric irreducible components of the fibres is a locally constructible function, for a morphism
  of finite presentation ([Stacks, Tag 055B]).
* `AlgebraicGeometry.exists_noetherian_model`: a scheme of finite presentation over an affine scheme
  is the base change of one over a Noetherian affine scheme.

## References

* [Stacks Project, Lemma 37.27.7 (Tag 055B)](https://stacks.math.columbia.edu/tag/055B)
-/

public section

open CategoryTheory Topology

namespace AlgebraicGeometry

universe u

open TopologicalSpace Limits

noncomputable section

/-- A morphism of finite presentation to an affine scheme is the base change of a morphism of finite
presentation over a Noetherian affine base: write the ring as the filtered colimit of the
subalgebras generated over `ℤ` by its finite subsets, each of which is Noetherian, and descend the
morphism to a finite stage. -/
theorem exists_noetherian_model {X : Scheme.{u}} (R : CommRingCat.{u})
    (f : X ⟶ Spec R) (hf : AlgebraicGeometry.FinitePresentation f) :
    ∃ (Y₀ X₀ : Scheme.{u}) (g : Spec R ⟶ Y₀) (f₀ : X₀ ⟶ Y₀),
      TopologicalSpace.NoetherianSpace Y₀ ∧ AlgebraicGeometry.FinitePresentation f₀ ∧
      Nonempty (Over.mk f ≅ (Over.pullback g).obj (Over.mk f₀)) := by
  let D := R.finiteSubalgebras.op ⋙ Scheme.Spec
  let cBase := Scheme.Spec.mapCone R.finiteSubalgebrasCocone.op
  let c : Cone D := { pt := Spec R, π := cBase.π }
  have hc : IsLimit c := by
    change IsLimit cBase
    exact isLimitOfPreserves _ R.finiteSubalgebrasIsColimit.op
  have : ∀ i, IsAffine (D.obj i) := fun i ↦ inferInstanceAs (IsAffine (Spec _))
  obtain ⟨i, Xi, hXi, e⟩ :=
    LimitFPObjectDescent.exists_model_of_finitePresentation D c hc (Over.mk f) hf
  refine ⟨D.obj i, Xi.left, c.π.app i, Xi.hom, ?_, hXi, e⟩
  have : Algebra.FiniteType ℤ (Algebra.adjoin ℤ (i.unop : Set R)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
  let := Algebra.FiniteType.isNoetherianRing ℤ (Algebra.adjoin ℤ (i.unop : Set R))
  change TopologicalSpace.NoetherianSpace
    (Spec (CommRingCat.of (Algebra.adjoin ℤ (i.unop : Set R))))
  infer_instance

private theorem componentCount_eq_of_iso {Y : Scheme.{u}} {X X' : Over Y} (e : X ≅ X') :
    geometricIrreducibleComponentCount X.hom =
      geometricIrreducibleComponentCount X'.hom := by
  funext y
  let K := SeparableClosure (Y.residueField y)
  let e₁ := (Over.pullback (Y.fromSpecResidueField y)).mapIso e
  let e₂ := (Over.pullback (Spec.map (CommRingCat.ofHom
    (algebraMap (Y.residueField y) K)))).mapIso e₁
  let e₃ : geometricFiber X.hom y K ≅ geometricFiber X'.hom y K :=
    (Over.forget _).mapIso e₂
  let h := Scheme.homeoOfIso e₃
  apply Set.encard_congr; apply Equiv.symm
  exact (irreducibleComponentsEquivOfIsPreirreducibleFiber h h.continuous h.isOpenMap
    (fun y ↦ (Set.subsingleton_singleton.preimage h.injective).isPreirreducible)
    h.surjective).toEquiv

private theorem isLocallyConstructible_componentCount_spec
    {X : Scheme.{u}}
    (R : CommRingCat.{u}) (f : X ⟶ Spec R) (hf : AlgebraicGeometry.FinitePresentation f) (n : ℕ∞) :
    IsLocallyConstructible {y | geometricIrreducibleComponentCount f y = n} := by
  obtain ⟨Y₀, X₀, g, f₀, hY₀, hf₀, ⟨e⟩⟩ := exists_noetherian_model R f hf
  have := hY₀
  have := hf₀.1
  have := hf₀.2.1
  have h := (isConstructible_of_constant_near_genericPoints (geometricIrreducibleComponentCount f₀)
    (exists_open_geometricIrreducibleComponentCount_eq f₀) n).isLocallyConstructible
  have he := componentCount_eq_of_iso e
  change geometricIrreducibleComponentCount f =
    geometricIrreducibleComponentCount (pullback.snd f₀ g) at he
  rw [he, geometricIrreducibleComponentCount_pullback]
  exact isLocallyConstructible_preimage g h

/-- **Tag 055B**: the level sets of the number of geometric irreducible components of the fibres of
a morphism of finite presentation are locally constructible. -/
@[stacks 055B]
public theorem isLocallyConstructible_geometricIrreducibleComponentCount_fiber
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : AlgebraicGeometry.FinitePresentation f) (n : ℕ∞) :
    IsLocallyConstructible {y : Y | geometricIrreducibleComponentCount f y = n} := by
  have := hf.1
  have := hf.2.1
  have := hf.2.2
  refine .of_isOpenCover Y.affineCover.isOpenCover_opensRange fun i ↦ ?_
  have hp : AlgebraicGeometry.FinitePresentation (pullback.snd f (Y.affineCover.f i)) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  have h₀ := isLocallyConstructible_componentCount_spec _
    (pullback.snd f (Y.affineCover.f i)) hp n
  have hfun := geometricIrreducibleComponentCount_pullback f (Y.affineCover.f i)
  have hcount : {y | geometricIrreducibleComponentCount
        (pullback.snd f (Y.affineCover.f i)) y = n} =
      {y | (geometricIrreducibleComponentCount f ∘ (Y.affineCover.f i)) y = n} := by
    ext y
    change geometricIrreducibleComponentCount (pullback.snd f (Y.affineCover.f i)) y = n ↔
      (geometricIrreducibleComponentCount f ∘ (Y.affineCover.f i)) y = n
    rw [congrFun hfun y]
  have h : IsLocallyConstructible
      {y | (geometricIrreducibleComponentCount f ∘ (Y.affineCover.f i)) y = n} :=
    cast (congrArg (fun s ↦ IsLocallyConstructible s) hcount) h₀
  have h' := h.preimage_of_isOpenEmbedding (Y.affineCover.f i).isoOpensRange.inv.isOpenEmbedding
  convert! h' using 1
  ext y
  change (geometricIrreducibleComponentCount f y.1 = n) ↔
    (geometricIrreducibleComponentCount f
      ((Y.affineCover.f i) ((Y.affineCover.f i).isoOpensRange.inv y)) = n)
  have he := congrArg (fun k : (Y.affineCover.f i).opensRange.toScheme ⟶ Y ↦ k y)
    (Scheme.Hom.isoOpensRange_inv_comp (Y.affineCover.f i))
  rw [show (Y.affineCover.f i) ((Y.affineCover.f i).isoOpensRange.inv y) = y.1 from he]

end

end AlgebraicGeometry
