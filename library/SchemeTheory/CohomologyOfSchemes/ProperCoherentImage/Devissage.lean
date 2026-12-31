/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperCoherentImage/Devissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCoherentImage.Basic
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Basic

/-!
# Higher direct images in short exact sequences

If the first two and the last two terms of an exact sequence of five modules are coherent, then so
is the middle one.  Hence, for a morphism `f` and a short exact sequence, coherence of all `Rᵖ f_*`
of the outer terms gives that of the middle term.

## Main definitions

* `AlgebraicGeometry.ProperCoherentImage.higherDirectImageDeltaFunctor`: the `Rᵖ f_*` as a
  `δ`-functor.

## Main results

* `AlgebraicGeometry.ProperCoherentImage.isCoherent_of_exact₄`,
  `AlgebraicGeometry.ProperCoherentImage.isCoherent_higherDirectImage_X₂_of_shortExact`: these
  statements.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 010Q, 01YG
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.ProperCoherentImage

/-! ### The five-term criterion for coherence -/

section FiveTerm

variable {Y : Type u} [TopologicalSpace Y]
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}

/-- Let `A₀ ⟶ A₁ ⟶ A₂ ⟶ A₃ ⟶ A₄` be an exact sequence of modules with `A₀`, `A₁`, `A₃` and `A₄`
coherent.  Then `A₂` is coherent. -/
theorem isCoherent_of_exact₄ {A₀ A₁ A₂ A₃ A₄ : SheafOfModules.{u} R}
    {f₀ : A₀ ⟶ A₁} {f₁ : A₁ ⟶ A₂} {f₂ : A₂ ⟶ A₃} {f₃ : A₃ ⟶ A₄}
    (w₀ : f₀ ≫ f₁ = 0) (w₁ : f₁ ≫ f₂ = 0) (w₂ : f₂ ≫ f₃ = 0)
    (e₀ : (ShortComplex.mk f₀ f₁ w₀).Exact) (e₁ : (ShortComplex.mk f₁ f₂ w₁).Exact)
    (e₂ : (ShortComplex.mk f₂ f₃ w₂).Exact)
    (h₀ : A₀.IsCoherent) (h₁ : A₁.IsCoherent) (h₃ : A₃.IsCoherent) (h₄ : A₄.IsCoherent) :
    A₂.IsCoherent :=
  ObjectProperty.prop_mid_of_exact₄
    (P := fun M : SheafOfModules.{u} R ↦ M.IsCoherent)
    (fun _ hA ↦ ObjectProperty.prop_obj₂_of_exact _ _ hA)
    w₀ w₁ w₂ e₀ e₁ e₂ h₀ h₁ h₃ h₄

end FiveTerm

attribute [local instance] HasDerivedCategory.standard

/-! ### The long exact sequence of higher direct images -/

/-- The higher direct images `Rᵖ f_*` as a cohomological `δ`-functor. -/
noncomputable def higherDirectImageDeltaFunctor {X S : Scheme.{u}} (f : X ⟶ S) :
    CategoryTheory.DeltaFunctor X.Modules S.Modules :=
  DCAG.DerivedIndexing.rightDerivedPlusDeltaFunctor (Scheme.Modules.pushforward f)
    (DCAG.DerivedIndexing.derivedDeltaFunctorStructure _)
    (DCAG.DerivedIndexing.canonicalδ _) (fun _ _ ↦ rfl)

/-! ### The two dévissage inputs -/

/-- The higher direct images of the zero module are coherent. -/
theorem isCoherent_higherDirectImage_terminal {X S : Scheme.{u}} (f : X ⟶ S) (p : ℕ) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus (p : ℤ)).obj (⊤_ X.Modules)).IsCoherent := by
  refine ObjectProperty.prop_of_isZero
    (P := fun M : SheafOfModules.{u} S.ringCatSheaf ↦ M.IsCoherent) ?_
  change IsZero (((higherDirectImageDeltaFunctor f).functor p).obj (⊤_ X.Modules))
  exact Functor.map_isZero _ ((isZero_zero X.Modules).of_iso
    (HasZeroObject.zeroIsoTerminal (C := X.Modules)).symm)

/-- If all higher direct images of `T.X₁` and `T.X₃` in a short exact sequence `T` are coherent,
then so are those of `T.X₂`. -/
theorem isCoherent_higherDirectImage_X₂_of_shortExact {X S : Scheme.{u}} (f : X ⟶ S)
    {T : ShortComplex X.Modules} (hT : T.ShortExact)
    (h₁ : ∀ p : ℕ, (((Scheme.Modules.pushforward f).rightDerivedPlus (p : ℤ)).obj T.X₁).IsCoherent)
    (h₃ : ∀ p : ℕ, (((Scheme.Modules.pushforward f).rightDerivedPlus (p : ℤ)).obj T.X₃).IsCoherent)
    (p : ℕ) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus (p : ℤ)).obj T.X₂).IsCoherent := by
  match p with
  | 0 =>
      exact isCoherent_of_exact₄
        (f₀ := (0 : ((higherDirectImageDeltaFunctor f).functor 0).obj T.X₁ ⟶
          ((higherDirectImageDeltaFunctor f).functor 0).obj T.X₁))
        (f₁ := ((higherDirectImageDeltaFunctor f).functor 0).map T.f)
        (f₂ := ((higherDirectImageDeltaFunctor f).functor 0).map T.g)
        (f₃ := (higherDirectImageDeltaFunctor f).δ hT 0)
        zero_comp ((higherDirectImageDeltaFunctor f).map_f_comp_map_g (S := T) 0)
        ((higherDirectImageDeltaFunctor f).map_g_δ hT 0)
        ((ShortComplex.exact_iff_mono _ rfl).2 ((higherDirectImageDeltaFunctor f).mono_map_f hT))
        ((higherDirectImageDeltaFunctor f).exact_map hT 0)
        ((higherDirectImageDeltaFunctor f).exact_δ₁ hT 0)
        (h₁ 0) (h₁ 0) (h₃ 0) (h₁ 1)
  | (q + 1) =>
      exact isCoherent_of_exact₄
        (f₀ := (higherDirectImageDeltaFunctor f).δ hT q)
        (f₁ := ((higherDirectImageDeltaFunctor f).functor (q + 1)).map T.f)
        (f₂ := ((higherDirectImageDeltaFunctor f).functor (q + 1)).map T.g)
        (f₃ := (higherDirectImageDeltaFunctor f).δ hT (q + 1))
        ((higherDirectImageDeltaFunctor f).δ_map_f hT q)
        ((higherDirectImageDeltaFunctor f).map_f_comp_map_g (S := T) (q + 1))
        ((higherDirectImageDeltaFunctor f).map_g_δ hT (q + 1))
        ((higherDirectImageDeltaFunctor f).exact_δ₂ hT q)
        ((higherDirectImageDeltaFunctor f).exact_map hT (q + 1))
        ((higherDirectImageDeltaFunctor f).exact_δ₁ hT (q + 1))
        (h₃ q) (h₁ (q + 1)) (h₃ (q + 1)) (h₁ (q + 2))

/-! ### Noetherianness of the source -/

/-- A scheme that is proper over an affine locally Noetherian scheme is Noetherian. -/
theorem isNoetherian_of_isProper_of_isAffine {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S]
    [IsLocallyNoetherian S] [IsProper f] : IsNoetherian X :=
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  ⟨⟩


end AlgebraicGeometry.ProperCoherentImage
