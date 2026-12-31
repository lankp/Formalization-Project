/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/HenselianRings/EtaleLocalRingBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import SchemeTheory.EtaleCohomology.LocalAcyclicity.VanishingCyclesFibre
import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens

/-!
# The étale local ring as a henselization, and sections on a fibre product

## Main results

* `AlgebraicGeometry.isHenselization_etaleLocalRing`: the étale local ring is a henselization of the
  local ring.
* `AlgebraicGeometry.isSepClosure_residueField_etaleLocalRing`: its residue field is a separable
  closure of the residue field of the local ring.
* `AlgebraicGeometry.isPushout_appLE_of_isPullback_inter`: the sections of a fibre product of
  schemes on a product of affine opens.

## References

* [Stacks Project, Tag 03PS](https://stacks.math.columbia.edu/tag/03PS)
* [Stacks Project, Tag 0GIP](https://stacks.math.columbia.edu/tag/0GIP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace AlgebraicGeometry

section Henselization

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (s : GeometricPoint S)

/-- The isomorphism of the separable closure with the residue field of the étale local ring respects
residues of elements of the local ring. -/
theorem etaleResidueFieldSeparableClosureEquiv_residue
    (r : ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))) :
    etaleResidueFieldSeparableClosureEquiv B S hS s
        (algebraMap (ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField))))
          ↥(separableClosure
            (ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField))))
            s.residueField) (residue _ r)) =
      residue ↥(etaleLocalRing B S hS s) (algebraMap _ ↥(etaleLocalRing B S hS s) r) := by
  have hloc : IsLocalHom (etaleLocalRingEquivStrictHenselization B S hS s).toRingHom :=
    IsLocalHom.of_surjective _ (etaleLocalRingEquivStrictHenselization B S hS s).surjective
  have h1 := (geometricHenselizationTower S s).strictHenselizationResidueEquiv_residue r
  have h2 := ResidueField.map_residue
    (etaleLocalRingEquivStrictHenselization B S hS s).toRingHom
    (algebraMap _ (geometricHenselizationTower S s).strictHenselization r)
  have h3 := (strictHenselizationEquivEtaleStalk B S hS s
    (geometricHenselizationTower S s)).property.1 r
  change ResidueField.mapEquiv (etaleLocalRingEquivStrictHenselization B S hS s)
    ((geometricHenselizationTower S s).strictHenselizationResidueEquiv _) = _
  rw [h1]
  exact h2.trans (congrArg _ h3)

/-- The étale local ring is the henselization of the local ring for its residue field. -/
instance isHenselization_etaleLocalRing :
    IsHenselization ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))
      (ResidueField ↥(etaleLocalRing B S hS s)) ↥(etaleLocalRing B S hS s) :=
  IsHenselization.of_ind_etale inferInstance
    (DCAG.indEtale_iff.mp (indEtale_etaleLocalRing B S hS s))
    ⟨RingEquiv.refl _, fun x ↦ ResidueField.map_residue _ x⟩

/-- The residue field of the étale local ring at `s` is the separable closure of the residue field
of the local ring in the field of `s`. -/
def etaleResidueFieldSeparableClosureAlgEquiv :
    ↥(separableClosure
        (ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField))))
        s.residueField) ≃ₐ[
      ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))]
      ResidueField ↥(etaleLocalRing B S hS s) :=
  { etaleResidueFieldSeparableClosureEquiv B S hS s with
    commutes' := fun c ↦ by
      obtain ⟨r, rfl⟩ := residue_surjective
        (R := ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))) c
      exact (etaleResidueFieldSeparableClosureEquiv_residue B S hS s r).trans
        (ResidueField.map_residue (algebraMap _ ↥(etaleLocalRing B S hS s)) r).symm }

/-- The residue field of the étale local ring is a separable closure of that of the local ring. -/
instance isSepClosure_residueField_etaleLocalRing :
    IsSepClosure (ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField))))
      (ResidueField ↥(etaleLocalRing B S hS s)) :=
  have := IsSepClosure.sep_closed
    (ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField))))
    (K := ↥(separableClosure
      (ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField))))
      s.residueField))
  ⟨IsSepClosed.of_ringEquiv
      (etaleResidueFieldSeparableClosureAlgEquiv B S hS s).symm.toRingEquiv,
    AlgEquiv.Algebra.isSeparable (etaleResidueFieldSeparableClosureAlgEquiv B S hS s)⟩

end Henselization

section Chart

variable {X S S' X' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {g' : X' ⟶ X} {f' : X' ⟶ S'}

/-- Let `X' = X ×_S S'`, and let `V ⊆ X` and `W ⊆ S'` be affine opens over an affine open `U` of
`S`. Then the intersection of the preimages of `V` and `W` in `X'` is affine. -/
theorem isAffineOpen_of_isPullback (sq : IsPullback g' f' f g)
    {U : S.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    {W : S'.Opens} (hW : IsAffineOpen W) (hVU : V ≤ f ⁻¹ᵁ U) (hWU : W ≤ g ⁻¹ᵁ U)
    {U' : X'.Opens} (hU'def : U' = g' ⁻¹ᵁ V ⊓ f' ⁻¹ᵁ W) : IsAffineOpen U' :=
  IsAffineOpen.inf_preimage_of_isPullback sq hU hV hVU hW hWU hU'def

/-- Let `X' = X ×_S S'`, let `V ⊆ X` and `W ⊆ S'` be affine opens over an affine open `U` of `S`,
and let `U'` be the intersection of their preimages. Then `Γ(X', U') = Γ(X, V) ⊗_{Γ(S, U)} Γ(S',
W)`. -/
theorem isPushout_appLE_of_isPullback_inter (sq : IsPullback g' f' f g)
    {U : S.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    {W : S'.Opens} (hW : IsAffineOpen W) (hVU : V ≤ f ⁻¹ᵁ U) (hWU : W ≤ g ⁻¹ᵁ U)
    {U' : X'.Opens} (hU'def : U' = g' ⁻¹ᵁ V ⊓ f' ⁻¹ᵁ W) (hU'V : U' ≤ g' ⁻¹ᵁ V)
    (hU'W : U' ≤ f' ⁻¹ᵁ W) :
    IsPushout (f.appLE U V hVU) (g.appLE U W hWU) (g'.appLE V U' hU'V)
      (f'.appLE W U' hU'W) :=
  isPushout_appLE_of_isPullback sq hU hV hVU hW hWU hU'def

end Chart

end AlgebraicGeometry
