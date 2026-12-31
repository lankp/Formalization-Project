/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StrictTransform/DifferentCentres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.SupportedQuotient.Basic

/-!
# Sections with support in a closed subset, on an open

Let `F` be a module on a scheme and `Z` a subset. The module has no nonzero section with support in
`Z` over an open `U` if its restriction to `U` has none. This holds for the pullback of `F` along a
morphism that is an open immersion on `U`, if `F` has no nonzero section with support in `Z`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.supportedSections_eq_zero_of_restrict_open`
* `AlgebraicGeometry.Scheme.Modules.supportedSections_restrict_pullback_eq_zero`

## References

* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 080H](https://stacks.math.columbia.edu/tag/080H)
* [Stacks Project, Tag 084L](https://stacks.math.columbia.edu/tag/084L)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- If the restriction of a module to an open `U` has no nonzero section with support in `Z`, then a
section over `U` with support in `Z` is zero. -/
theorem supportedSections_eq_zero_of_restrict_open (G : X.Modules) (Z : Set X)
    (U : X.Opens)
    (h : ∀ (U' : U.toScheme.Opens) (t : Γ(G.restrict U.ι, U')),
      t ∈ (supportedSectionsSubmodule (U.ι.base ⁻¹' Z)
        (G.restrict U.ι)).toSubmodule.obj (op U') → t = 0)
    (s : Γ(G, U)) (hs : s ∈ (supportedSectionsSubmodule Z G).toSubmodule.obj (op U)) :
    s = 0 := by
  have himg : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := Scheme.Opens.ι_image_top U
  replace hs := (mem_supportedSectionsSubmodule_iff Z G U s).mp hs
  have hmem : G.presheaf.map (eqToHom himg).op s ∈
      (supportedSectionsSubmodule (U.ι.base ⁻¹' Z)
        (G.restrict U.ι)).toSubmodule.obj (op (⊤ : U.toScheme.Opens)) := by
    refine (mem_supportedSectionsSubmodule_iff (U.ι.base ⁻¹' Z) (G.restrict U.ι) ⊤ _).mpr ?_
    intro x hx hxZ
    have hxImg : U.ι.base x ∈ U.ι ''ᵁ (⊤ : U.toScheme.Opens) := ⟨x, trivial, rfl⟩
    have h0 := ConcreteCategory.congr_hom (germ_restrictStalkNatIso_hom_app U.ι x G hx)
      (G.presheaf.map (eqToHom himg).op s)
    have hRHS : (ConcreteCategory.hom (G.presheaf.germ
        (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) (U.ι.base x) hxImg))
        (G.presheaf.map (eqToHom himg).op s) = 0 :=
      (TopCat.Presheaf.germ_res_apply G.presheaf (eqToHom himg) (U.ι.base x) hxImg s).trans
        (hs (U.ι.base x) x.2 hxZ)
    have hz : (ConcreteCategory.hom ((restrictStalkNatIso U.ι x).hom.app G))
        ((ConcreteCategory.hom ((G.restrict U.ι).presheaf.germ ⊤ x hx))
          (G.presheaf.map (eqToHom himg).op s)) = 0 :=
      (ConcreteCategory.comp_apply _ _ _).symm.trans (h0.trans hRHS)
    exact (ConcreteCategory.bijective_of_isIso
      ((restrictStalkNatIso U.ι x).hom.app G)).injective (hz.trans (map_zero _).symm)
  exact (ConcreteCategory.bijective_of_isIso (G.presheaf.map (eqToHom himg).op)).injective
    ((h ⊤ _ hmem).trans (map_zero _).symm)

/-- Let `p` be a morphism that is an open immersion on `U`. If `F` has no nonzero section with
support in `Z`, then the restriction of `p^* F` to `U` has none with support in `p⁻¹ Z`. -/
theorem supportedSections_restrict_pullback_eq_zero {Y : Scheme.{u}} (p : X ⟶ Y)
    (Z : Set Y) (F : Y.Modules)
    (hF : ∀ (U : Y.Opens) (s : Γ(F, U)),
      s ∈ (supportedSectionsSubmodule Z F).toSubmodule.obj (op U) → s = 0)
    (U : X.Opens) [IsOpenImmersion (U.ι ≫ p)]
    (U' : U.toScheme.Opens) (t : Γ(((Scheme.Modules.pullback p).obj F).restrict U.ι, U'))
    (ht : t ∈ (supportedSectionsSubmodule (U.ι.base ⁻¹' (p.base ⁻¹' Z))
      (((Scheme.Modules.pullback p).obj F).restrict U.ι)).toSubmodule.obj (op U')) : t = 0 := by
  have hset : (U.ι ≫ p).base ⁻¹' Z = U.ι.base ⁻¹' (p.base ⁻¹' Z) := rfl
  have h0 := supportedSections_eq_zero_of_pullback (U.ι ≫ p) Z F hF
  rw [hset] at h0
  exact supportedSections_eq_zero_of_mono _
    (((restrictFunctorIsoPullback U.ι).app ((Scheme.Modules.pullback p).obj F)).hom ≫
      ((Scheme.Modules.pullbackComp U.ι p).app F).hom) inferInstance h0 U' t ht

end AlgebraicGeometry.Scheme.Modules

end
