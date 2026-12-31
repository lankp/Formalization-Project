/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StrictTransform/OpenRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.AlgebraicGeometry.StrictTransform.Basic
public import SchemeTheory.PropertiesOfSchemes.SupportedSectionsRestrict

/-!
# Strict transforms on opens

Let `f : X ⟶ S`, `b : S' ⟶ S` and `f₂ : Y ⟶ T`, `b₂ : T' ⟶ T` be morphisms of schemes and `E`, `E₂`
ideal sheaves on `S'` and `T'`. Let `j` be an open immersion of `Y ×_T T'` in `X ×_S S'` such that
the inverse images of the supports correspond. Then the strict transform of `Y` is the restriction
of that of `X`, and the same holds for modules.

## Main results

* `DCAG.StrictTransform.ideal_comap_of_isOpenImmersion`
* `DCAG.StrictTransform.schemeRestrictIso`: the restriction of the strict transform of a scheme.
* `DCAG.StrictTransform.sheafRestrictIso`: the restriction of the strict transform of a module.
* `DCAG.StrictTransform.moduleRestrictIso`: the same on the strict transforms of the schemes.

## References

* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 080Y](https://stacks.math.columbia.edu/tag/080Y)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Let `g ≫ i = i' ≫ h`. If `F'` is the pullback of `F` along `h`, then the pullback of `F'` along
`i'` is that of `F` along `i` and `g`. -/
def pullbackModuleIsoOfSquare {X Y X' Y' : Scheme.{u}} (i : X ⟶ Y) (i' : X' ⟶ Y')
    (g : X' ⟶ X) (h : Y' ⟶ Y) (w : g ≫ i = i' ≫ h) (F : Y.Modules) (F' : Y'.Modules)
    (e : F' ≅ (Scheme.Modules.pullback h).obj F) :
    (Scheme.Modules.pullback i').obj F' ≅
      (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback i).obj F) :=
  (Scheme.Modules.pullback i').mapIso e ≪≫ (Scheme.Modules.pullbackComp i' h).app F ≪≫
    (Scheme.Modules.pullbackCongr w.symm).app F ≪≫
    ((Scheme.Modules.pullbackComp g i).app F).symm

end AlgebraicGeometry.Scheme.Modules

namespace DCAG.StrictTransform

open AlgebraicGeometry.Scheme.Modules hiding pullback

variable {X S S' Y T T' : Scheme.{u}} (f : X ⟶ S) (b : S' ⟶ S) (E : S'.IdealSheafData)
  (f₂ : Y ⟶ T) (b₂ : T' ⟶ T) (E₂ : T'.IdealSheafData)

/-- The ideal of the strict transform of `Y` is the inverse image along `j` of that of the strict
transform of `X`. -/
theorem ideal_comap_of_isOpenImmersion [QuasiCompact (exceptionalComplement f b E).ι]
    [QuasiCompact (exceptionalComplement f₂ b₂ E₂).ι]
    (j : baseChange f₂ b₂ ⟶ baseChange f b) [IsOpenImmersion j]
    (hZ : exceptionalPreimage f₂ b₂ E₂ = j.base ⁻¹' exceptionalPreimage f b E) :
    (ideal f b E).comap j = ideal f₂ b₂ E₂ := by
  refine Scheme.IdealSheafData.ext (funext fun U ↦ ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, ideal_eq, ideal_eq]
  refine Ideal.ext fun s ↦ Ideal.mem_comap.trans ?_
  exact (mem_supportedSectionsSubmodule_restrict_iff' j (exceptionalPreimage f b E)
      (exceptionalPreimage f₂ b₂ E₂) hZ (SheafOfModules.unit (baseChange f b).ringCatSheaf) U.1
      ((restrictUnitIso j).inv.app U.1 s)).symm.trans
    (mem_supportedSectionsSubmodule_iso_iff (exceptionalPreimage f₂ b₂ E₂)
      (restrictUnitIso j).symm U.1 s)

/-- The strict transform of `Y` is the base change along `j` of that of `X`. -/
def schemeRestrictIso [QuasiCompact (exceptionalComplement f b E).ι]
    [QuasiCompact (exceptionalComplement f₂ b₂ E₂).ι]
    (j : baseChange f₂ b₂ ⟶ baseChange f b) [IsOpenImmersion j]
    (hZ : exceptionalPreimage f₂ b₂ E₂ = j.base ⁻¹' exceptionalPreimage f b E) :
    scheme f₂ b₂ E₂ ≅ Limits.pullback (ideal f b E).subschemeι j :=
  eqToIso (congrArg Scheme.IdealSheafData.subscheme
      (ideal_comap_of_isOpenImmersion f b E f₂ b₂ E₂ j hZ)).symm ≪≫
    (ideal f b E).comapIso j ≪≫ pullbackSymmetry j (ideal f b E).subschemeι

/-- The isomorphism `schemeRestrictIso` is compatible with the inclusions in `Y ×_T T'`. -/
@[reassoc]
lemma schemeRestrictIso_hom_snd [QuasiCompact (exceptionalComplement f b E).ι]
    [QuasiCompact (exceptionalComplement f₂ b₂ E₂).ι]
    (j : baseChange f₂ b₂ ⟶ baseChange f b) [IsOpenImmersion j]
    (hZ : exceptionalPreimage f₂ b₂ E₂ = j.base ⁻¹' exceptionalPreimage f b E) :
    (schemeRestrictIso f b E f₂ b₂ E₂ j hZ).hom ≫
        pullback.snd (ideal f b E).subschemeι j =
      (ideal f₂ b₂ E₂).subschemeι := by
  rw [schemeRestrictIso, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
    pullbackSymmetry_hom_comp_snd, Scheme.IdealSheafData.comapIso_hom_fst, eqToIso.hom]
  exact AlgebraicGeometry.eqToHom_subscheme_comp_subschemeι _ _
    (ideal_comap_of_isOpenImmersion f b E f₂ b₂ E₂ j hZ).symm

/-- If the pullbacks of `F` and `F₂` agree on `Y ×_T T'`, then the strict transform of `F₂` is the
pullback along `j` of that of `F`. -/
def sheafRestrictIso [QuasiCompact (exceptionalComplement f b E).ι]
    [QuasiCompact (exceptionalComplement f₂ b₂ E₂).ι]
    (j : baseChange f₂ b₂ ⟶ baseChange f b) [IsOpenImmersion j]
    (hZ : exceptionalPreimage f₂ b₂ E₂ = j.base ⁻¹' exceptionalPreimage f b E)
    (F : X.Modules) (F₂ : Y.Modules)
    (eF : (Scheme.Modules.pullback (pullback.fst f₂ b₂)).obj F₂ ≅
      (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback (pullback.fst f b)).obj F)) :
    sheaf f₂ b₂ E₂ F₂ ≅ (Scheme.Modules.pullback j).obj (sheaf f b E F) :=
  supportedQuotientRestrictIso j (exceptionalPreimage f b E) (exceptionalPreimage f₂ b₂ E₂) hZ
    ((Scheme.Modules.pullback (pullback.fst f b)).obj F)
    ((Scheme.Modules.pullback (pullback.fst f₂ b₂)).obj F₂) eF

/-- If the pullbacks of `F` and `F₂` agree on `Y ×_T T'`, then the strict transform of `F₂`, as a
module on the strict transform of `Y`, is the pullback of that of `F`. -/
def moduleRestrictIso [QuasiCompact (exceptionalComplement f b E).ι]
    [QuasiCompact (exceptionalComplement f₂ b₂ E₂).ι]
    (j : baseChange f₂ b₂ ⟶ baseChange f b) [IsOpenImmersion j]
    (hZ : exceptionalPreimage f₂ b₂ E₂ = j.base ⁻¹' exceptionalPreimage f b E)
    (F : X.Modules) (F₂ : Y.Modules)
    (eF : (Scheme.Modules.pullback (pullback.fst f₂ b₂)).obj F₂ ≅
      (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback (pullback.fst f b)).obj F)) :
    (Scheme.Modules.pullback (ideal f₂ b₂ E₂).subschemeι).obj (sheaf f₂ b₂ E₂ F₂) ≅
      (Scheme.Modules.pullback (schemeRestrictIso f b E f₂ b₂ E₂ j hZ).hom).obj
        ((Scheme.Modules.pullback
            (pullback.fst (ideal f b E).subschemeι j)).obj
          ((Scheme.Modules.pullback (ideal f b E).subschemeι).obj (sheaf f b E F))) := by
  set i := (ideal f b E).subschemeι with hi
  set i₂ := (ideal f₂ b₂ E₂).subschemeι with hi₂
  set eX := schemeRestrictIso f b E f₂ b₂ E₂ j hZ with heX
  have hleft : eX.hom ≫ pullback.snd i j = i₂ :=
    schemeRestrictIso_hom_snd f b E f₂ b₂ E₂ j hZ
  have hw : (eX.hom ≫ pullback.fst i j) ≫ i = i₂ ≫ j := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hleft]
  refine Scheme.Modules.pullbackModuleIsoOfSquare i i₂ (eX.hom ≫ pullback.fst i j) j hw
      (sheaf f b E F) (sheaf f₂ b₂ E₂ F₂)
      (sheafRestrictIso f b E f₂ b₂ E₂ j hZ F F₂ eF) ≪≫ ?_
  exact ((Scheme.Modules.pullbackComp eX.hom (pullback.fst i j)).app
    ((Scheme.Modules.pullback i).obj (sheaf f b E F))).symm

end DCAG.StrictTransform

end
