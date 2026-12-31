/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; a hypothesis removed; names, docstrings, proofs.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Quasicoherent
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperSupport
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Support.SchemeTheoreticCoherent
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.FiniteFibres
public import SchemeTheory.CohomologyOfSchemes.RelativeCechAcyclic.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly

/-!
# Higher direct images of a coherent module with proper support

Let `S` be a locally Noetherian scheme, `f : X ⟶ S` a morphism locally of finite type and `F` a
coherent `𝒪_X`-module whose support is proper over `S`.  Then `R^p f_* F` is coherent for every `p`
([Stacks, Tag 08DS]).  The module `F` is the direct image of a coherent module `G` on its
scheme-theoretic support `Z`, which is proper over `S`, and `R^p f_* F ≅ R^p (Z ⟶ S)_* G`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProperSupportCoherent.rightDerivedPushforwardCompIso`: the isomorphism
  `R^n (i ≫ f)_* G ≅ R^n f_*(i_* G)` for `i` affine and `G` quasi-coherent.
* `DCAG.AlgebraicGeometry.ProperSupportCoherent.rightDerivedPlusPushforwardCompIso`: the same for
  the functors `rightDerivedPlus`.

## Main results

* `DCAG.AlgebraicGeometry.ProperSupportCoherent.exists_isProper_rightDerivedPlus_iso`: the higher
  direct images of `F` are those of a coherent module along a proper morphism.
* `DCAG.AlgebraicGeometry.ProperSupportCoherent.isCoherent_rightDerivedPlus_of_isProperOver_supp`:
  the higher direct images of `F` are coherent.

## References

* [Stacks Project, Tag 08DS](https://stacks.math.columbia.edu/tag/08DS)
* [Stacks Project, Tag 089W](https://stacks.math.columbia.edu/tag/089W)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.ProperSupportCoherent

-- The priority exceeds that of the instances for modules on ringed spaces.
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-! ### Pushing forward along an affine morphism -/

section Transfer

variable {Z X S : Scheme.{u}} (i : Z ⟶ X) [IsAffineHom i] (f : X ⟶ S) (G : Z.Modules)
  [G.IsQuasicoherent]

/-- **The isomorphism `R^n (i ≫ f)_* G ≅ R^n f_*(i_* G)`** for `i` affine and `G` quasi-coherent
([Stacks, Tag 089W]). -/
def rightDerivedPushforwardCompIso (n : ℕ) :
    ((Scheme.Modules.pushforward (i ≫ f)).rightDerived n).obj G ≅
      ((Scheme.Modules.pushforward f).rightDerived n).obj
        ((Scheme.Modules.pushforward i).obj G) :=
  DCAG.Cohomology.AffineComparison.rightDerivedCollapseIso (Scheme.Modules.pushforward i)
    (Scheme.Modules.pushforward f)
    (fun I hI ↦
      DCAG.AlgebraicGeometry.RelativeCechAcyclic.rightAcyclic_pushforward_obj_injective i f I hI)
    G (DCAG.Cohomology.AffineComparison.rightAcyclic_pushforward_of_isAffineHom i G) n

/-- The isomorphism `R^n (i ≫ f)_* G ≅ R^n f_*(i_* G)` for `i` affine and `G` quasi-coherent, for
the functors `rightDerivedPlus` in a degree `n ≥ 0`. -/
def rightDerivedPlusPushforwardCompIso (n : ℕ) :
    ((Scheme.Modules.pushforward (i ≫ f)).rightDerivedPlus (n : ℤ)).obj G ≅
      ((Scheme.Modules.pushforward f).rightDerivedPlus (n : ℤ)).obj
        ((Scheme.Modules.pushforward i).obj G) :=
  ((DCAG.DerivedIndexing.rightDerivedIso
      (Scheme.Modules.pushforward (i ≫ f)) n).app G).symm ≪≫
    rightDerivedPushforwardCompIso i f G n ≪≫
    (DCAG.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward f) n).app
      ((Scheme.Modules.pushforward i).obj G)

/-- The modules `R^p (i ≫ f)_* G` and `R^p f_*(i_* G)` are isomorphic for `i` affine, `G`
quasi-coherent and every integer `p`. -/
theorem nonempty_rightDerivedPlusPushforwardCompIso (p : ℤ) :
    Nonempty (((Scheme.Modules.pushforward (i ≫ f)).rightDerivedPlus p).obj G ≅
      ((Scheme.Modules.pushforward f).rightDerivedPlus p).obj
        ((Scheme.Modules.pushforward i).obj G)) := by
  rcases lt_or_ge p 0 with hp | hp
  · exact ⟨(DCAG.AlgebraicGeometry.HigherDirectImage.isZero_higherDirectImage_of_neg
      (i ≫ f) G p hp).iso
      (DCAG.AlgebraicGeometry.HigherDirectImage.isZero_higherDirectImage_of_neg f
        ((Scheme.Modules.pushforward i).obj G) p hp)⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    exact ⟨rightDerivedPlusPushforwardCompIso i f G n⟩

end Transfer

/-! ### Coherence of the higher direct images -/

section Reduction

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S] [LocallyOfFiniteType f]
  (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]

/-- If the support of a quasi-coherent module `F` of finite type is proper over `S`, then there are
a closed subscheme `Z` of `X`, proper over `S`, and a coherent module `G` on `Z` with
`R^p f_* F ≅ R^p (Z ⟶ S)_* G` for every `p`. -/
theorem exists_isProper_rightDerivedPlus_iso
    (hF : IsProperOver f ⟨SheafOfModules.supp F, SheafOfModules.isClosed_supp F⟩) :
    ∃ (J : X.IdealSheafData) (G : J.subscheme.Modules),
      G.IsCoherent ∧ IsProper (J.subschemeι ≫ f) ∧
        ∀ p : ℤ, Nonempty
          (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj F ≅
            ((Scheme.Modules.pushforward (J.subschemeι ≫ f)).rightDerivedPlus p).obj G) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨G, hG, ⟨e⟩⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_coherent_module_on_schemeTheoreticSupport F
  have : G.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent G
  refine ⟨AlgebraicGeometry.Scheme.Modules.schemeTheoreticSupport F, G, hG,
    (AlgebraicGeometry.Scheme.Modules.isProperOver_supp_iff_isProper_schemeTheoreticSupport
      f F).1 hF, fun p ↦ ?_⟩
  obtain ⟨c⟩ := nonempty_rightDerivedPlusPushforwardCompIso
    (AlgebraicGeometry.Scheme.Modules.schemeTheoreticSupport F).subschemeι f G p
  exact ⟨((Scheme.Modules.pushforward f).rightDerivedPlus p).mapIso e.symm ≪≫ c.symm⟩

/-- **[Stacks, Tag 08DS].**  Let `S` be locally Noetherian, `f : X ⟶ S` locally of finite type and
`F` quasi-coherent of finite type with support proper over `S`.  Then `R^p f_* F` is coherent for
every `p`. -/
@[stacks 08DS]
theorem isCoherent_rightDerivedPlus_of_isProperOver_supp
    (hF : IsProperOver f ⟨SheafOfModules.supp F, SheafOfModules.isClosed_supp F⟩)
    (p : ℤ) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj F).IsCoherent := by
  rcases lt_or_ge p 0 with hp | hp
  · exact DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_isZero
      (R := S.ringCatSheaf)
      (DCAG.AlgebraicGeometry.HigherDirectImage.isZero_higherDirectImage_of_neg f F p hp)
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    obtain ⟨J, G, hG, hJ, he⟩ := exists_isProper_rightDerivedPlus_iso f F hF
    have := hJ
    have := hG
    have := _root_.AlgebraicGeometry.ProperCoherenceWitness.isCoherent_higherDirectImage
      (J.subschemeι ≫ f) G n
    exact DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := S.ringCatSheaf)
      (he (n : ℤ)).some

end Reduction

end DCAG.AlgebraicGeometry.ProperSupportCoherent

end
