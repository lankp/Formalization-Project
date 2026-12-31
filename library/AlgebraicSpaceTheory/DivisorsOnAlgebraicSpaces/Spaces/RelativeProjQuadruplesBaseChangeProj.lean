/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjQuadruplesBaseChangeProj.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesAlgebraicSpace
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.RelativeProjRepresentsBaseChange
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly

/-!
# The comparison of relative Projs under base change

For points `g : Z ⟶ X` and `h : Z' ⟶ Z`, the morphism `Proj_{Z'}((g ∘ h)^*𝒜) ⟶ Proj_Z(g^*𝒜)` induced
by the functor of quadruples is the isomorphism with `Proj_{Z'}(h^*(g^*𝒜))` followed by the base
change of the relative Proj on schemes.

## Main definitions

* `AlgebraicGeometry.Space.GradedAlgebraRestriction.restrictProjIso`: the isomorphism
  `Proj_{Z'}((g ∘ h)^*𝒜) ≅ Proj_{Z'}(h^*(g^*𝒜))`.

## Main results

* `AlgebraicGeometry.Space.GradedAlgebraRestriction.fibreToF_comp`: `fibreToF` for a composite.
* `AlgebraicGeometry.Space.GradedAlgebraRestriction.toScheme_map_projComparison`: the two morphisms
  agree.

## References

* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

universe u

namespace AlgebraicGeometry.Space

namespace GradedAlgebraRestriction

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

section Comp

variable {r : GradedAlgebraPoints B S hS X} (ρ : GradedAlgebraRestriction r)

/-- An element of `F(W)` over `g ∘ h ∘ τ`, seen as a quadruple of `g^*𝒜` over `τ ≫ h`, is the base
change along `h` of the same element, seen as a quadruple of `(g ∘ h)^*𝒜 ≅ h^*(g^*𝒜)` over `τ`. -/
theorem fibreToF_comp {Z Z' W : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) (h : Z' ⟶ Z)
    (τ : W ⟶ Z') (f : yoneda.obj W ⟶ X) (hf : yoneda.map (τ ≫ h) ≫ g = f)
    (hf' : yoneda.map τ ≫ yoneda.map h ≫ g = f)
    (q : Quot (UnionRel (f := 𝟙 ((BigFppfOver.toScheme B S hS).obj W)) (A := r.algebra W f))) :
    ρ.fibreToF g (τ ≫ h) f hf q =
      F.baseChangeUp ((BigFppfOver.toScheme B S hS).map h) (r.algebra Z g)
        (F.algebraTransport (unitalHomInverse (ρ.restrict h g (yoneda.map h ≫ g) rfl)
            (ρ.isIso_restrict_app h g _ rfl))
          (isIso_unitalHomInverse_app (ρ.restrict h g (yoneda.map h ≫ g) rfl)
            (ρ.isIso_restrict_app h g _ rfl))
          (ρ.fibreToF (yoneda.map h ≫ g) τ f hf' q)) := by
  set φ := BigFppfOver.toScheme B S hS
  set Θ := baseAlgebraCompHomOf (r.algebra Z g) (φ.map τ) (φ.map h) (φ.map (τ ≫ h))
    (φ.map_comp τ h).symm
  set Ψ := (baseAlgebraMapHom (φ.map τ) (ρ.restrict h g (yoneda.map h ≫ g) rfl)).comp Θ
  have hΨiso : ∀ n : ℤ, IsIso (Ψ.app n) := fun n ↦ inferInstance
  set v := (F.algebraTransportEquiv (ρ.restrict (τ ≫ h) g f hf)
    (ρ.isIso_restrict_app _ g f hf) _).symm (⟨𝟙 _, q⟩ : F (r.algebra W f) (φ.obj W))
  have hv : (⟨𝟙 _, q⟩ : F (r.algebra W f) (φ.obj W)) =
      F.algebraTransport (ρ.restrict (τ ≫ h) g f hf) (ρ.isIso_restrict_app _ g f hf) v :=
    ((F.algebraTransportEquiv _ _ _).apply_symm_apply _).symm
  have hv' : (⟨𝟙 _, q⟩ : F (r.algebra W f) (φ.obj W)) =
      F.algebraTransport (ρ.restrict τ (yoneda.map h ≫ g) f hf')
        (ρ.isIso_restrict_app _ _ f hf') (F.algebraTransport Ψ hΨiso v) := by
    rw [F.algebraTransport_algebraTransport _ _ _ _ (fun n ↦ inferInstance)]
    refine hv.trans ?_
    congr 1
    exact ρ.restrict_comp h τ g (yoneda.map h ≫ g) f rfl hf' hf
  have hR := (ρ.fibreToF_eq (yoneda.map h ≫ g) τ f hf' q hv').trans
    ((congrArg (F.baseChangeUp (φ.map τ) (r.algebra Z' (yoneda.map h ≫ g)))
      (F.algebraTransport_algebraTransport _ _ (fun n ↦ inferInstance)
        (fun n ↦ inferInstance) hΨiso v).symm).trans
      (F.baseChangeUp_algebraTransport (φ.map τ) (ρ.restrict h g (yoneda.map h ≫ g) rfl)
        (ρ.isIso_restrict_app h g _ rfl) _))
  rw [hR, ρ.fibreToF_eq g (τ ≫ h) f hf q hv]
  exact ((congrArg (F.baseChangeUp (φ.map h) (r.algebra Z g))
    ((F.algebraTransportEquiv (ρ.restrict h g (yoneda.map h ≫ g) rfl)
      (ρ.isIso_restrict_app h g _ rfl) _).symm_apply_apply _)).trans
    (F.baseChangeUp_baseChangeUp (φ.map τ) (φ.map h) (φ.map (τ ≫ h))
      (φ.map_comp τ h).symm v)).symm

end Comp

variable {Â : ∀ T : BigFppfOver B S hS, (yoneda.obj T ⟶ X) →
      SheafGradedAlgebra ((BigFppfOver.toScheme B S hS).obj T)}
    (ρ : GradedAlgebraRestriction (GradedAlgebraPoints.ofQuasicoherentFamily Â))
    (hc : ∀ (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X),
      B.Contains (relativeProj (Â T f)).scheme)

/-- The isomorphism `Proj_{Z'}((g ∘ h)^*𝒜) ≅ Proj_{Z'}(h^*(g^*𝒜))` induced by the restriction maps.
-/
def restrictProjIso {Z Z' : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) (h : Z' ⟶ Z) :
    (relativeProj (Â Z' (yoneda.map h ≫ g))).scheme ≅
      (relativeProj ((Â Z g).pullback ((BigFppfOver.toScheme B S hS).map h))).scheme :=
  relativeProjCongr (ρ.restrict h g (yoneda.map h ≫ g) rfl) (ρ.isIso_restrict_app h g _ rfl)

/-- The value of `projPoint g s` at `w`, seen as a quadruple of `g^*𝒜`, is the one that belongs to
the morphism `w ≫ s` to the relative Proj. -/
theorem fibreToF_projPoint_val {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (s : T ⟶ projObj Â g (hc Z g)) (W : BigFppfOver B S hS)
    (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W)) (w : W ⟶ T) :
    ρ.fibreToF g (w ≫ s ≫ projHom Â g (hc Z g)) _ rfl ((ρ.projPoint g (hc Z g) s).val W hW w) =
      ((relativeProjRepresentableByFunctor (Â Z g)).homEquiv
        ((BigFppfOver.toScheme B S hS).map s)).val _ hW ((BigFppfOver.toScheme B S hS).map w) :=
  ρ.fibreToF_fibreOfF g _ _ rfl _ (homEquiv_val_fst _ _ _ _ _)

/-- Equal elements of the limit have equal values under `fibreToF`. -/
theorem fibreToF_val_eq_of_eq {Z T W : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) (t : W ⟶ Z)
    {ξ ξ₂ : LimPoint ρ T} (hξ : ξ = ξ₂)
    (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W)) (w : W ⟶ T)
    (hf : yoneda.map t ≫ g = yoneda.map w ≫ ξ.point)
    (hf₂ : yoneda.map t ≫ g = yoneda.map w ≫ ξ₂.point) :
    ρ.fibreToF g t _ hf (ξ.val W hW w) = ρ.fibreToF g t _ hf₂ (ξ₂.val W hW w) := by
  subst hξ
  rfl

/-- The element of the limit that belongs to `projComparison` is the one of the identity of the
relative Proj over `Z'`. -/
private theorem projPoint_projComparison {Z Z' : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (h : Z' ⟶ Z) :
    ρ.projPoint g (hc Z g) (ρ.projComparison hc g h) =
      ρ.projPoint (yoneda.map h ≫ g) (hc Z' _) (𝟙 _) := by
  have e := congrArg (fun α ↦ α.app (op (projObj Â (yoneda.map h ≫ g) (hc Z' _)))
    (𝟙 (projObj Â (yoneda.map h ≫ g) (hc Z' _)))) (ρ.isPullback_projComparison hc g h).2
  exact (ρ.relativeProjFunctorEquiv_projToFunctor hc g (ρ.projComparison hc g h)).symm.trans
    ((congrArg (ρ.relativeProjFunctorEquiv hc _) e).trans
      (ρ.relativeProjFunctorEquiv_projToFunctor hc (yoneda.map h ≫ g) (𝟙 _)))

/-- The quadruples that belong to `restrictProjIso` followed by the base change along `h`. -/
private theorem homEquiv_restrictProjIso_comp_val {Z Z' : BigFppfOver B S hS}
    (g : yoneda.obj Z ⟶ X) (h : Z' ⟶ Z) (W : BigFppfOver B S hS)
    (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W))
    (w : W ⟶ projObj Â (yoneda.map h ≫ g) (hc Z' _)) :
    ((relativeProjRepresentableByFunctor (Â Z g)).homEquiv
      ((ρ.restrictProjIso g h).hom ≫
        DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist.baseChangeHom (Â Z g)
          ((BigFppfOver.toScheme B S hS).map h))).val _ hW
      ((BigFppfOver.toScheme B S hS).map w) =
      F.baseChangeUp ((BigFppfOver.toScheme B S hS).map h) (situationAlgebra (Â Z g))
        (F.algebraTransport (unitalHomInverse (ρ.restrict h g (yoneda.map h ≫ g) rfl)
            (ρ.isIso_restrict_app h g _ rfl))
          (isIso_unitalHomInverse_app (ρ.restrict h g (yoneda.map h ≫ g) rfl)
            (ρ.isIso_restrict_app h g _ rfl))
          (ρ.fibreToF (yoneda.map h ≫ g) (w ≫ 𝟙 _ ≫ projHom Â (yoneda.map h ≫ g) (hc Z' _)) _ rfl
            ((ρ.projPoint (yoneda.map h ≫ g) (hc Z' _) (𝟙 _)).val W hW w))) := by
  refine (homEquiv_comp_baseChangeHom_val (Â Z g) ((BigFppfOver.toScheme B S hS).map h)
    (ρ.restrictProjIso g h).hom _ hW ((BigFppfOver.toScheme B S hS).map w)).trans ?_
  refine congrArg (F.baseChangeUp ((BigFppfOver.toScheme B S hS).map h)
    (situationAlgebra (Â Z g))) ?_
  rw [ρ.fibreToF_projPoint_val hc (yoneda.map h ≫ g) (𝟙 _) _ hW w]
  exact homEquiv_comp_relativeProjCongr_val (A₁ := Â Z' (yoneda.map h ≫ g))
    (A₂ := (Â Z g).pullback ((BigFppfOver.toScheme B S hS).map h))
    (ρ.restrict h g (yoneda.map h ≫ g) rfl)
    (ρ.isIso_restrict_app h g _ rfl) (𝟙 _) _ hW ((BigFppfOver.toScheme B S hS).map w)

/-- For `h : Z' ⟶ Z`, the morphism `Proj_{Z'}((g ∘ h)^*𝒜) ⟶ Proj_Z(g^*𝒜)` is the isomorphism
`restrictProjIso` followed by the base change of the relative Proj on schemes (Stacks 01O3). -/
theorem toScheme_map_projComparison {Z Z' : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (h : Z' ⟶ Z) :
    (BigFppfOver.toScheme B S hS).map (ρ.projComparison hc g h) =
      (ρ.restrictProjIso g h).hom ≫
        DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist.baseChangeHom (Â Z g)
          ((BigFppfOver.toScheme B S hS).map h) := by
  have hpH : ρ.projComparison hc g h ≫ projHom Â g (hc Z g) =
      projHom Â (yoneda.map h ≫ g) (hc Z' _) ≫ h :=
    (ρ.relativeProjPoints hc).fibreComparison_comp_fibreHom Z g h
  apply (relativeProjRepresentableByFunctor (Â Z g)).homEquiv.injective
  apply (Scheme.QcExtension.equivQcOpen _ _).injective
  ext V hV
  have hO : CompactSpace ((BigFppfOver.toScheme B S hS).obj
      (openSiteObject B S hS (projObj Â (yoneda.map h ≫ g) (hc Z' _)) V)) :=
    isCompact_iff_compactSpace.mp hV
  set ι := openSiteObjectHom B S hS (projObj Â (yoneda.map h ≫ g) (hc Z' _)) V
  set p' := ρ.projPoint (yoneda.map h ≫ g) (hc Z' _) (𝟙 _)
  have hcomm : ι ≫ ρ.projComparison hc g h ≫ projHom Â g (hc Z g) =
      (ι ≫ projHom Â (yoneda.map h ≫ g) (hc Z' _)) ≫ h := by rw [hpH]; rfl
  refine Eq.trans ?_ (ρ.homEquiv_restrictProjIso_comp_val hc g h _ hO ι).symm
  refine (ρ.fibreToF_projPoint_val hc g (ρ.projComparison hc g h) _ hO ι).symm.trans ?_
  refine (ρ.fibreToF_val_eq_of_eq g (ι ≫ ρ.projComparison hc g h ≫ projHom Â g (hc Z g))
    (ρ.projPoint_projComparison hc g h) hO ι rfl (by rw [hpH]; rfl)).trans ?_
  refine (ρ.fibreToF_congr g hcomm (yoneda.map ι ≫ p'.point) (by rw [hpH]; rfl) (by rfl)
    (p'.val _ hO ι)).trans ?_
  exact ρ.fibreToF_comp g h (ι ≫ projHom Â (yoneda.map h ≫ g) (hc Z' _))
    (yoneda.map ι ≫ p'.point) (by rfl) rfl (p'.val _ hO ι)

end GradedAlgebraRestriction

end AlgebraicGeometry.Space

end
