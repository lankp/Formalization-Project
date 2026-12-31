/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwoAffineCech/FibreDims.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.LimitsOfSchemes.CanonicalDescent
public import SchemeTheory.LimitsOfSchemes.Descend
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.FieldExtension

/-!
# Cohomology of the fibres of a proper morphism

Let `f : Y ⟶ T` be a proper morphism, `L` a quasi-coherent module on `Y` and `t ∈ T`.  The dimension
of the cohomology of `L` on the fibre over `t` does not change under an extension of the residue
field, nor under base change.

## Main definitions

* `fibreCohomology`: the cohomology of `L` on the fibre over `t`.

## Main results

* `finrank_eq_of_isPullback`: extensions of the residue field.
* `finrank_fibreCohomology_eq_of_isPullback`: base change.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 02KH
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.FibreCohomology

/-- An isomorphism of modules gives an isomorphism of their cohomology over a field. -/
def cohomologyOverFieldMapIso (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    {F G : X.Modules} (e : F ≅ G) (n : ℕ) :
    cohomologyOverField k f F n ≅ cohomologyOverField k f G n :=
  (ModuleCat.restrictScalars _).mapIso
    (((_root_.SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived n).mapIso e)

variable {Y T : Scheme.{u}} (f : Y ⟶ T) (L : Y.Modules) (t : T)

/-- The fibre `Y ×_T Spec κ(t)`. -/
abbrev fibreAt : Scheme.{u} := pullback f (T.fromSpecResidueField t)

/-- The projection of the fibre to `Y`. -/
abbrev fibreAtMap : fibreAt f t ⟶ Y := pullback.fst _ _

/-- The structure morphism of the fibre. -/
abbrev fibreAtProj : fibreAt f t ⟶ Spec (T.residueField t) := pullback.snd _ _

/-- The cohomology `Hⁿ` of the restriction of `L` to the fibre over `t`, a vector space over `κ(t)`.
-/
abbrev fibreCohomology (n : ℕ) : ModuleCat.{u} (T.residueField t) :=
  cohomologyOverField (T.residueField t) (fibreAtProj f t)
    ((Scheme.Modules.pullback (fibreAtMap f t)).obj L) n

/-- The fibre over `t` is a fibre product. -/
private theorem isPullback_fibreAt :
    IsPullback (fibreAtMap f t) (fibreAtProj f t) f (T.fromSpecResidueField t) :=
  IsPullback.of_hasPullback _ _

variable [IsProper f] [L.IsQuasicoherent]

/-- For an extension `K` of `κ(t)` the cohomology of `L` on `Y ×_T Spec K` has the dimension of that
on the fibre over `t`. -/
theorem finrank_eq_of_isPullback {K : Type u} [Field K] (φ : T.residueField t ⟶ CommRingCat.of K)
    {Z : Scheme.{u}} (gZ : Z ⟶ Y) (fZ : Z ⟶ Spec (.of K))
    (hZ : IsPullback gZ fZ f (Spec.map φ ≫ T.fromSpecResidueField t)) (M : Z.Modules)
    (eM : M ≅ (Scheme.Modules.pullback gZ).obj L) (n : ℕ) :
    Module.finrank K (cohomologyOverField K fZ M n) =
      Module.finrank (T.residueField t) (fibreCohomology f L t n) := by
  let : Algebra (T.residueField t) K := φ.hom.toAlgebra
  have hfib := isPullback_fibreAt f t
  let gZ' : Z ⟶ fibreAt f t := hfib.lift gZ (fZ ≫ Spec.map φ) (by
    rw [hZ.w, Category.assoc])
  have hgZ' : gZ' ≫ fibreAtMap f t = gZ := hfib.lift_fst _ _ _
  have hsq : IsPullback gZ' fZ (fibreAtProj f t) (Spec.map φ) :=
    IsPullback.of_right (h₁₂ := fibreAtMap f t) (v₁₃ := f)
      (h₂₂ := T.fromSpecResidueField t) (by rwa [hgZ']) (hfib.lift_snd _ _ _) hfib
  have hsq' : IsPullback gZ' fZ (fibreAtProj f t)
      (Spec.map (CommRingCat.ofHom (algebraMap (T.residueField t) K))) := hsq
  have hproper : IsProper (fibreAtProj f t) :=
    MorphismProperty.of_isPullback hfib inferInstance
  have h := finrank_cohomologyOverField_baseChange_field (T.residueField t) K gZ' fZ
    (fibreAtProj f t) hsq' ((Scheme.Modules.pullback (fibreAtMap f t)).obj L) n
  rw [← h]
  refine LinearEquiv.finrank_eq (cohomologyOverFieldMapIso K fZ ?_ n).toLinearEquiv
  exact eM ≪≫ (Scheme.Modules.pullbackCongr hgZ'.symm).app L ≪≫
    ((Scheme.Modules.pullbackComp gZ' (fibreAtMap f t)).app L).symm

/-- For a base change `h : S ⟶ T` the cohomology on the fibre over a point `x` of `S` has the
dimension of that on the fibre over `h(x)`. -/
theorem finrank_fibreCohomology_eq_of_isPullback {Y' S : Scheme.{u}} (q : Y' ⟶ Y) (f' : Y' ⟶ S)
    (h : S ⟶ T) (hq : IsPullback q f' f h) (L' : Y'.Modules)
    (eL : L' ≅ (Scheme.Modules.pullback q).obj L) (x : S) (n : ℕ) :
    Module.finrank (S.residueField x) (fibreCohomology f' L' x n) =
      Module.finrank (T.residueField (h x)) (fibreCohomology f L (h x) n) := by
  have hbig := (isPullback_fibreAt f' x).paste_horiz hq
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField] at hbig
  exact finrank_eq_of_isPullback f L (h x) (h.residueFieldMap x) _ _ hbig _
    ((Scheme.Modules.pullback (fibreAtMap f' x)).mapIso eL ≪≫
      (Scheme.Modules.pullbackComp (fibreAtMap f' x) q).app L) n

end DCAG.FibreCohomology
