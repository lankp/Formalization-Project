/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StrictTransform/CompositionModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import SchemeTheory.Divisors.CompositionBlowUp
public import SchemeTheory.Divisors.CompositionScheme
public import SchemeTheory.MoreOnFlatness.Blowup.Separation
public import SchemeTheory.MoreOnFlatness.Flattening.SupportedSectionsFlatPullback
public import SchemeTheory.PropertiesOfSchemes.SupportedSectionsRestrict

/-!
# Iterated strict transforms of a module

Let `f : X ⟶ S` be a morphism of schemes and `F` a module on `X`. The strict transform of `F` along
a blowup of `S` is a module on the strict transform of `X`. For two successive blowups that are the
blowup in one center, the iterated strict transform is the strict transform along the latter.

## Main definitions

* `DCAG.ClosedImmersion.pullbackPushforwardCounitIso`: the isomorphism `i^* i_* G ≅ G` for a closed
  immersion.
* `AlgebraicGeometry.strictTransformBlowUpModule`: the strict transform of a module, on the strict
  transform of `X`.
* `AlgebraicGeometry.pushforwardStrictTransformBlowUpModuleIso`: its image on the base change of
  `X`.

## Main results

* `AlgebraicGeometry.exists_strictTransformBlowUpModule_iso_comp`

## References

* [Stacks Project, Tag 080I](https://stacks.math.columbia.edu/tag/080I)
* [Stacks Project, Tag 080G](https://stacks.math.columbia.edu/tag/080G)
* [Stacks Project, Tag 080E](https://stacks.math.columbia.edu/tag/080E)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.ClosedImmersion

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]

/-- The isomorphism `i^* i_* G ≅ G` for a closed immersion `i`. -/
def pullbackPushforwardCounitIso (G : Z.Modules) :
    (Scheme.Modules.pullback i).obj ((Scheme.Modules.pushforward i).obj G) ≅ G :=
  haveI := full_pushforward i
  haveI := faithful_pushforward i
  asIso ((Scheme.Modules.pullbackPushforwardAdjunction i).counit.app G)

end DCAG.ClosedImmersion

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- The strict transform of a module `F` on `X`, as a module on the strict transform of `X`. -/
abbrev strictTransformBlowUpModule (f : X ⟶ S) (I : S.IdealSheafData) (F : X.Modules) :
    (DCAG.StrictTransform.scheme f (blowUpToBase I) (exceptionalIdeal I)).Modules :=
  (Scheme.Modules.pullback
      (DCAG.StrictTransform.ideal f (blowUpToBase I) (exceptionalIdeal I)).subschemeι).obj
    (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F)

/-- The strict transform of `F` on the base change of `X` is the direct image of that on the strict
transform of `X`. -/
def pushforwardStrictTransformBlowUpModuleIso (f : X ⟶ S) (I : S.IdealSheafData)
    (F : X.Modules) :
    (Scheme.Modules.pushforward
          (DCAG.StrictTransform.ideal f (blowUpToBase I) (exceptionalIdeal I)).subschemeι).obj
        (strictTransformBlowUpModule f I F) ≅
      DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F := by
  haveI := DCAG.ClosedImmersion.full_pushforward
    (DCAG.StrictTransform.ideal f (blowUpToBase I) (exceptionalIdeal I)).subschemeι
  haveI := DCAG.ClosedImmersion.faithful_pushforward
    (DCAG.StrictTransform.ideal f (blowUpToBase I) (exceptionalIdeal I)).subschemeι
  have hess : (Scheme.Modules.pushforward
      (DCAG.StrictTransform.ideal f (blowUpToBase I) (exceptionalIdeal I)).subschemeι).essImage
      (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F) :=
    ⟨(Scheme.Modules.pushforward (strictTransformBlowUpComapIso f I).hom).obj
        (DCAG.StrictTransform.sheaf (𝟙 X) (blowUpToBase (I.comap f))
          (exceptionalIdeal (I.comap f)) F),
      ⟨(Scheme.Modules.pushforwardComp (strictTransformBlowUpComapIso f I).hom
          (DCAG.StrictTransform.ideal f (blowUpToBase I)
            (exceptionalIdeal I)).subschemeι).app _ ≪≫
        (strictTransformSheafBlowUpIso f I F).symm⟩⟩
  haveI : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction
      (DCAG.StrictTransform.ideal f (blowUpToBase I) (exceptionalIdeal I)).subschemeι).unit.app
      (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F)) :=
    (Adjunction.isIso_unit_app_iff_mem_essImage _).mpr hess
  exact (asIso ((Scheme.Modules.pullbackPushforwardAdjunction
    (DCAG.StrictTransform.ideal f (blowUpToBase I) (exceptionalIdeal I)).subschemeι).unit.app
    (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F))).symm

/-- The inclusion of the strict transform of `X` in the base change of `X`. -/
private abbrev stIdealι (f : X ⟶ S) (I : S.IdealSheafData) :
    DCAG.StrictTransform.scheme f (blowUpToBase I) (exceptionalIdeal I) ⟶
      DCAG.StrictTransform.baseChange f (blowUpToBase I) :=
  (DCAG.StrictTransform.ideal f (blowUpToBase I) (exceptionalIdeal I)).subschemeι

/-- The base change of `stIdealι f I` to the blowup in `J`. -/
private abbrev stBaseChangeι (f : X ⟶ S) (I : S.IdealSheafData) (J : (blowUp I).IdealSheafData) :
    DCAG.StrictTransform.baseChange (strictTransformToBlowUp f I) (blowUpToBase J) ⟶
      DCAG.StrictTransform.baseChange (pullback.snd f (blowUpToBase I)) (blowUpToBase J) :=
  baseChangeInducedMap (stIdealι f I) (pullback.snd f (blowUpToBase I)) (blowUpToBase J)

private instance isClosedImmersion_stBaseChangeι (f : X ⟶ S) (I : S.IdealSheafData)
    (J : (blowUp I).IdealSheafData) : IsClosedImmersion (stBaseChangeι f I J) :=
  MorphismProperty.of_isPullback (isPullback_baseChangeInducedMap (stIdealι f I)
    (pullback.snd f (blowUpToBase I)) (blowUpToBase J)) inferInstance

/-- The strict transform along the blowup in `J` of the strict transform of `F`, as a module on the
strict transform of `X` or on the base change of `X`. -/
private def pushforwardStBaseChangeIso (f : X ⟶ S) (I : S.IdealSheafData)
    (J : (blowUp I).IdealSheafData) (F : X.Modules) [F.IsQuasicoherent] :
    (Scheme.Modules.pushforward (stBaseChangeι f I J)).obj
        (DCAG.StrictTransform.sheaf (strictTransformToBlowUp f I) (blowUpToBase J)
          (exceptionalIdeal J) (strictTransformBlowUpModule f I F)) ≅
      DCAG.StrictTransform.sheaf (pullback.snd f (blowUpToBase I)) (blowUpToBase J)
        (exceptionalIdeal J) (DCAG.StrictTransform.sheaf f (blowUpToBase I)
          (exceptionalIdeal I) F) :=
  AlgebraicGeometry.sheafPushforwardIso (stIdealι f I) (pullback.snd f (blowUpToBase I))
      (blowUpToBase J) (exceptionalIdeal J) (strictTransformBlowUpModule f I F) ≪≫
    DCAG.SupportedQuotient.supportedSectionsCokernelIso
      (DCAG.StrictTransform.exceptionalPreimage (pullback.snd f (blowUpToBase I))
        (blowUpToBase J) (exceptionalIdeal J))
      ((Scheme.Modules.pullback (pullback.fst (pullback.snd f (blowUpToBase I))
          (blowUpToBase J))).mapIso (pushforwardStrictTransformBlowUpModuleIso f I F))

/-- Let `K` be a center on `S` whose blowup is the composite of the blowups in `I` and `J` and whose
support is `Supp I ∪ b (Supp J)`. The strict transform along the blowup in `J` of the strict
transform of `X` and `F` along that in `I` is their strict transform along the blowup in `K`. -/
theorem exists_strictTransformBlowUpModule_iso_comp (f : X ⟶ S) (I K : S.IdealSheafData)
    (J : (blowUp I).IdealSheafData)
    (hK : K.supportSet = I.supportSet ∪ (blowUpToBase I).base '' J.supportSet)
    (e : Over.mk (blowUpToBase J ≫ blowUpToBase I) ≅ Over.mk (blowUpToBase K))
    (F : X.Modules) [F.IsQuasicoherent] :
    ∃ k : DCAG.StrictTransform.scheme (strictTransformToBlowUp f I) (blowUpToBase J)
        (exceptionalIdeal J) ≅
      DCAG.StrictTransform.scheme f (blowUpToBase K) (exceptionalIdeal K),
      k.hom ≫ strictTransformToBlowUp f K =
          strictTransformToBlowUp (strictTransformToBlowUp f I) J ≫ e.hom.left ∧
        Nonempty (strictTransformBlowUpModule (strictTransformToBlowUp f I) J
            (strictTransformBlowUpModule f I F) ≅
          (Scheme.Modules.pullback k.hom).obj (strictTransformBlowUpModule f K F)) := by
  obtain ⟨g, hg, hgS, s, -⟩ :=
    DCAG.StrictTransform.strictTransformSheaf_comp_blowUp f I K J hK e F
  obtain ⟨k, hkX, hkS⟩ := DCAG.StrictTransform.strictTransform_comp_blowUp f I K J hK e
  have hk : k.hom ≫ stIdealι f K =
      stIdealι (strictTransformToBlowUp f I) J ≫ stBaseChangeι f I J ≫ g.hom := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, hg]
      rw [← Category.assoc (stBaseChangeι f I J), baseChangeInducedMap_fst]
      simp only [Category.assoc]
      exact hkX
    · simp only [Category.assoc, hgS]
      rw [← Category.assoc (stBaseChangeι f I J), baseChangeInducedMap_snd]
      exact hkS
  refine ⟨k, by simpa only [strictTransformToBlowUp, Category.assoc] using hkS, ⟨?_⟩⟩
  exact (Scheme.Modules.pullback (stIdealι (strictTransformToBlowUp f I) J)).mapIso
      ((DCAG.ClosedImmersion.pullbackPushforwardCounitIso (stBaseChangeι f I J) _).symm ≪≫
        (Scheme.Modules.pullback (stBaseChangeι f I J)).mapIso
          (pushforwardStBaseChangeIso f I J F ≪≫ s.symm) ≪≫
        (Scheme.Modules.pullbackComp (stBaseChangeι f I J) g.hom).app _) ≪≫
    (Scheme.Modules.pullbackComp (stIdealι (strictTransformToBlowUp f I) J)
      (stBaseChangeι f I J ≫ g.hom)).app _ ≪≫
    (Scheme.Modules.pullbackCongr hk.symm).app _ ≪≫
    ((Scheme.Modules.pullbackComp k.hom (stIdealι f K)).app _).symm

end AlgebraicGeometry

end
