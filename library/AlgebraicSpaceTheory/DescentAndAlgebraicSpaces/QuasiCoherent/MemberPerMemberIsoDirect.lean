/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberPerMemberIsoDirect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberPairNaturality
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberPerMemberIso
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteComparison

/-!
# The module on `X` given by a descent datum

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.exists_memberReading`: for a descent datum for an
  étale covering there is a quasi-coherent module on `X` whose restrictions are the modules of the
  datum, compatibly with the transition isomorphisms.

## References

* [Stacks, Tag 04W6]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

section CoverDense

variable [hcd : (memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)]

section Reading

variable (D : DescentDatum B S hS Yi f)
  (M : Modules.{u, u} B S hS X.1 X.2)
  (β : (memberRestriction B S hS Yi f hf).obj M ≅
    memberSheafOfLaws B S hS Yi f hf
        (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)
        (isSemilinearFunctorial_memberDatumAb B S hS Yi f hf D)
        (isSheaf_memberDatumAbFunctor B S hS Yi f hf D))
  (τ : ∀ i, (etaleModulePullback.{u, u} B S hS (f i) (hf i)).obj M ≅ D.F i)
  (hτ : ∀ (i : I) (V : SmallEtale B S hS (Yi i).1),
    (τ i).hom.val.app (Opposite.op V) =
      β.hom.val.app (Opposite.op (memberPair B S hS Yi f hf i V)))

include hτ in
/-- The isomorphisms `τᵢ` and `β` have the same values on sections. -/
theorem memberReading_app_apply (i : I) (V : SmallEtale B S hS (Yi i).1)
    (t : ((etaleModulePullback.{u, u} B S hS (f i) (hf i)).obj M).val.obj (Opposite.op V)) :
    (τ i).hom.val.app (Opposite.op V) t =
      β.hom.val.app (Opposite.op (memberPair B S hS Yi f hf i V)) t :=
  apply_congr (hτ i V) fun φ ↦ ModuleCat.Hom.hom φ t

include β hτ in
/-- The isomorphisms `τᵢ` are compatible with the transition isomorphisms on sections over the
charts of the `Yᵢ ×_X Yⱼ`. -/
theorem memberReading_compat (i j : I)
    (Z : SmallEtale B S hS (pair B S hS Yi f i j).1)
    (σ : M.val.obj (Opposite.op ((smallEtalePostcomp B S hS (f i) (hf i)).obj
      ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
        (isEtale_pairFst B S hS Yi f hf i j)).obj Z)))) :
    (τ j).hom.val.app
        (Opposite.op ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
          (isEtale_pairSnd B S hS Yi f hf i j)).obj Z))
        (M.val.map (pairChartConnect B S hS Yi f hf Z).op σ) =
      etaleSect B S hS (pairSnd B S hS Yi f i j)
          (isEtale_pairSnd B S hS Yi f hf i j) (D.F j) Z
        ((D.transition i j).hom.val.app (Opposite.op Z)
          (etaleSectInv B S hS (pairFst B S hS Yi f i j)
            (isEtale_pairFst B S hS Yi f hf i j) (D.F i) Z
            ((τ i).hom.val.app
              (Opposite.op ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
                (isEtale_pairFst B S hS Yi f hf i j)).obj Z)) σ))) :=
  ((memberReading_app_apply B S hS Yi f hf D M β τ hτ j _
          (M.val.map (pairChartConnect B S hS Yi f hf Z).op σ)).trans
      (memberNaturality_on_pairChart B S hS Yi f hf D M β i j Z σ)).trans
    (apply_congr (memberReading_app_apply B S hS Yi f hf D M β τ hτ i _ σ)
        (fun t ↦ etaleSect B S hS (pairSnd B S hS Yi f i j)
            (isEtale_pairSnd B S hS Yi f hf i j) (D.F j) Z
          ((D.transition i j).hom.val.app (Opposite.op Z)
            (etaleSectInv B S hS (pairFst B S hS Yi f i j)
              (isEtale_pairFst B S hS Yi f hf i j) (D.F i) Z t)))).symm

end Reading

include hcd in
/-- Let the site of the charts of the `fᵢ` be dense in the small étale site of `X`. For each
descent datum there are a quasi-coherent module `M` on `X` and isomorphisms of its restrictions
with the modules of the datum that are compatible with the transition isomorphisms. -/
theorem exists_memberReading (D : DescentDatum B S hS Yi f) :
    ∃ (M : Modules.{u, u} B S hS X.1 X.2) (_ : M.IsQuasicoherentOnSite)
      (τ : ∀ i, (etaleModulePullback.{u, u} B S hS (f i) (hf i)).obj M ≅ D.F i),
      ∀ (i j : I) (Z : SmallEtale B S hS (pair B S hS Yi f i j).1)
        (σ : M.val.obj (Opposite.op ((smallEtalePostcomp B S hS (f i) (hf i)).obj
          ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
            (isEtale_pairFst B S hS Yi f hf i j)).obj Z)))),
        (τ j).hom.val.app
            (Opposite.op ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
              (isEtale_pairSnd B S hS Yi f hf i j)).obj Z))
            (M.val.map (pairChartConnect B S hS Yi f hf Z).op σ) =
          etaleSect B S hS (pairSnd B S hS Yi f i j)
              (isEtale_pairSnd B S hS Yi f hf i j) (D.F j) Z
            ((D.transition i j).hom.val.app (Opposite.op Z)
              (etaleSectInv B S hS (pairFst B S hS Yi f i j)
                (isEtale_pairFst B S hS Yi f hf i j) (D.F i) Z
                ((τ i).hom.val.app
                  (Opposite.op ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
                    (isEtale_pairFst B S hS Yi f hf i j)).obj Z)) σ))) := by
  have : (memberRestriction B S hS Yi f hf).EssSurj := inferInstance
  obtain ⟨M, ⟨β⟩⟩ := this.mem_essImage
    (memberSheafOfLaws B S hS Yi f hf (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)
      (isSemilinearFunctorial_memberDatumAb B S hS Yi f hf D)
      (isSheaf_memberDatumAbFunctor B S hS Yi f hf D))
  obtain ⟨τ, hτ⟩ := exists_memberRestrictionIso B S hS Yi f hf D M β
  exact ⟨M, isQuasicoherentOnSite_of_memberDatumSheaf_iso B S hS Yi f hf D M β, τ,
    memberReading_compat B S hS Yi f hf D M β τ hτ⟩

end CoverDense

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
