/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedStalkCompositionTails.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkComposition

/-!
# Composition of the stalk formula and of derived extension of scalars

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of schemes and `x : X`. The map of stalks of `f ≫ g` is
equal to the composite of those of `g` and `f`, but not by definition. The composition isomorphisms
for extension of scalars and for the stalks of pullbacks are transported along this equation.

## Main results

* `DCAG.ModuleSkyscraper.pullbackStalkIso_comp_inv_app`: the stalk formula for `(f ≫ g)^* N` in
  terms of those for `f` and `g`.
* `AlgebraicGeometry.derivedStalkExtensionCompIso_hom_app_comp_comparison`: the composition
  isomorphism for derived extension of scalars along the maps of stalks commutes with the maps to
  the underived one.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry RingedSpaceModuleAdjunction
open CochainComplex.DerivedExtensionScalars

universe u

namespace DCAG.DerivedExtensionScalarsComp

attribute [local instance] HasDerivedCategory.standard

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Let `φ = b ∘ a` for ring homomorphisms. The isomorphism
`extendScalars a ⋙ extendScalars b ≅ extendScalars φ` given by uniqueness of adjoints is the inverse
of `ModuleCat.extendScalarsComp`, transported along `φ = b ∘ a`. -/
theorem leftAdjointCompIso_restrictScalarsComp'
    (a : R →+* S) (b : S →+* T) (φ : R →+* T) (h : φ = b.comp a) :
    Adjunction.leftAdjointCompIso (ModuleCat.extendRestrictScalarsAdj.{u, u, u} a)
        (ModuleCat.extendRestrictScalarsAdj.{u, u, u} b)
        (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ)
        (ModuleCat.restrictScalarsComp'.{u} a b φ h).symm =
      (ModuleCat.extendScalarsComp.{u} a b).symm ≪≫
        eqToIso (congrArg ModuleCat.extendScalars.{u} h.symm) := by
  subst h
  exact Iso.ext rfl

/-- Let `φ = b ∘ a` for ring homomorphisms. The composition isomorphism for derived extension of
scalars along `a`, `b` and `φ` commutes with the maps to underived extension of scalars. -/
theorem derivedExtensionScalarsCompIso_eqToIso_comp_comparison
    (a : R →+* S) (b : S →+* T) (φ : R →+* T) (h : φ = b.comp a)
    (C : CochainComplex (ModuleCat.{u} R) ℤ) :
    (derivedExtensionScalarsCompIso a b ≪≫
          eqToIso (congrArg
            (fun ψ ↦ (totalDerivedExtensionScalars.{u, u, u} ψ).functor) h.symm)).hom.app
          (DerivedCategory.Q.obj C) ≫
        (totalDerivedExtensionScalars.{u, u, u} φ).comparison.app C =
      (totalDerivedExtensionScalars.{u, u, u} b).functor.map
          ((totalDerivedExtensionScalars.{u, u, u} a).comparison.app C) ≫
        (totalDerivedExtensionScalars.{u, u, u} b).comparison.app
          (((ModuleCat.extendScalars a).mapHomologicalComplex (ComplexShape.up ℤ)).obj C) ≫
        (extensionScalarsComplexCompIso a b).hom.app C ≫
        eqToHom (congrArg (fun ψ ↦ (extensionOfScalarsComplex.{u, u, u} ψ).obj C) h.symm) := by
  subst h
  simp only [eqToIso_refl, Iso.trans_refl, eqToHom_refl]
  exact derivedExtensionScalarsCompIso_hom_app_comp_comparison a b C

/-- **The transported composition isomorphism, read backwards against the untransported one.**
At an object `C` of the derived category of `R`-modules, the transport of
`derivedExtensionScalarsCompIso` along an equation `φ = b ∘ a`, read backwards and followed by the
untransported isomorphism, is the transport alone.

A chase that meets the transported merge on one side and — because that is what the characterizing
equation produces — the untransported one on the other cancels the two with this and keeps only
the transport.  Proved by substituting the equation, after which both sides are identities. -/
theorem compIso_eqToIso_inv_app_comp_compIso_hom_app
    (a : R →+* S) (b : S →+* T) (φ : R →+* T) (h : φ = b.comp a)
    (C : DerivedCategory (ModuleCat.{u} R)) :
    (derivedExtensionScalarsCompIso a b ≪≫
            eqToIso (congrArg
              (fun ψ => (totalDerivedExtensionScalars.{u, u, u} ψ).functor) h.symm)).inv.app C ≫
        (derivedExtensionScalarsCompIso a b).hom.app C =
      eqToHom (congrArg
        (fun ψ => (totalDerivedExtensionScalars.{u, u, u} ψ).functor.obj C) h) := by
  subst h
  simp only [eqToIso_refl, Iso.trans_refl, eqToHom_refl, Iso.inv_hom_id_app]

end DCAG.DerivedExtensionScalarsComp

namespace DCAG.ModuleSkyscraper

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)

/-- The composition isomorphism for extension of scalars along the maps of stalks is the inverse of
`ModuleCat.extendScalarsComp`, transported along `stalkMap_hom_comp`. -/
theorem extendScalarsStalkComp_eq :
    extendScalarsStalkComp f g x =
      (ModuleCat.extendScalarsComp.{u} (g.stalkMap (f x)).hom (f.stalkMap x).hom).symm ≪≫
        eqToIso (congrArg ModuleCat.extendScalars.{u} (stalkMap_hom_comp f g x).symm) :=
  DCAG.DerivedExtensionScalarsComp.leftAdjointCompIso_restrictScalarsComp'
    _ _ _ (stalkMap_hom_comp f g x)

/-- The stalk at `x` of `f^* g^* N ≅ (f ≫ g)^* N` is the composite of the inverse stalk formulas for
`f` and `g`, the composition isomorphism for extension of scalars and the stalk formula for `f ≫ g`.
-/
theorem modulesStalkFunctor_map_pullbackComp_hom_app (N : Z.Modules) :
    (modulesStalkFunctor X x).map ((Scheme.Modules.pullbackComp f g).hom.app N) =
      ((pullbackStalkIso f x).inv.app ((Scheme.Modules.pullback g).obj N) ≫
          (ModuleCat.extendScalars.{u} (f.stalkMap x).hom).map
            ((pullbackStalkIso g (f x)).inv.app N) ≫
          (extendScalarsStalkComp f g x).hom.app ((modulesStalkFunctor Z (g (f x))).obj N)) ≫
        (pullbackStalkIso (f ≫ g) x).hom.app N := by
  have hc : (ModuleCat.extendScalars.{u} (f.stalkMap x).hom).map
            ((pullbackStalkIso g (f x)).inv.app N) ≫
          (ModuleCat.extendScalars.{u} (f.stalkMap x).hom).map
            ((pullbackStalkIso g (f x)).hom.app N) ≫
          (pullbackStalkIso f x).hom.app ((Scheme.Modules.pullback g).obj N) ≫
            (modulesStalkFunctor X x).map ((Scheme.Modules.pullbackComp f g).hom.app N) =
        (pullbackStalkIso f x).hom.app ((Scheme.Modules.pullback g).obj N) ≫
          (modulesStalkFunctor X x).map ((Scheme.Modules.pullbackComp f g).hom.app N) :=
      Iso.inv_hom_id_assoc ((ModuleCat.extendScalars.{u} (f.stalkMap x).hom).mapIso
        ((pullbackStalkIso g (f x)).app N)) _
  rw [pullbackStalkIso_comp_app f g x N, Category.assoc, Category.assoc,
    Iso.hom_inv_id_app_assoc, hc, Iso.inv_hom_id_app_assoc]

/-- The stalk at `x` of `f^* g^* N ≅ (f ≫ g)^* N`, followed by the inverse stalk formula for
`f ≫ g`, is the composite of the inverse stalk formulas for `f` and `g` and the composition
isomorphism for extension of scalars. -/
theorem pullbackStalkIso_comp_inv_app (N : Z.Modules) :
    (modulesStalkFunctor X x).map ((Scheme.Modules.pullbackComp f g).hom.app N) ≫
        (pullbackStalkIso (f ≫ g) x).inv.app N =
      (pullbackStalkIso f x).inv.app ((Scheme.Modules.pullback g).obj N) ≫
        (ModuleCat.extendScalars.{u} (f.stalkMap x).hom).map
          ((pullbackStalkIso g (f x)).inv.app N) ≫
        (extendScalarsStalkComp f g x).hom.app ((modulesStalkFunctor Z (g (f x))).obj N) :=
  (Iso.comp_inv_eq ((pullbackStalkIso (f ≫ g) x).app N)).2
    (modulesStalkFunctor_map_pullbackComp_hom_app f g x N)

end DCAG.ModuleSkyscraper

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)

/-- The composition isomorphism for derived extension of scalars along the maps of stalks of `g` and
`f` commutes with the maps to underived extension of scalars. -/
theorem derivedStalkExtensionCompIso_hom_app_comp_comparison
    (C : CochainComplex (ModuleCat.{u} (ToType (Z.presheaf.stalk (g (f x))))) ℤ) :
    (derivedStalkExtensionCompIso f g x).hom.app (DerivedCategory.Q.obj C) ≫
        (totalDerivedExtensionScalars.{u, u, u} ((f ≫ g).stalkMap x).hom).comparison.app C =
      (totalDerivedExtensionScalars.{u, u, u} (f.stalkMap x).hom).functor.map
          ((totalDerivedExtensionScalars.{u, u, u} (g.stalkMap (f x)).hom).comparison.app C) ≫
        (totalDerivedExtensionScalars.{u, u, u} (f.stalkMap x).hom).comparison.app
          (((ModuleCat.extendScalars (g.stalkMap (f x)).hom).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj C) ≫
        (DCAG.DerivedExtensionScalarsComp.extensionScalarsComplexCompIso
          (g.stalkMap (f x)).hom (f.stalkMap x).hom).hom.app C ≫
        eqToHom (congrArg (fun ψ ↦ (extensionOfScalarsComplex.{u, u, u} ψ).obj C)
          (DCAG.ModuleSkyscraper.stalkMap_hom_comp f g x).symm) :=
  DCAG.DerivedExtensionScalarsComp.derivedExtensionScalarsCompIso_eqToIso_comp_comparison
    _ _ _ (DCAG.ModuleSkyscraper.stalkMap_hom_comp f g x) C

/-- **The transported merge, read backwards against the untransported one.**  At an object `C` of
the derived category of `𝒪_{Z, g (f x)}`-modules, `derivedStalkExtensionCompIso` read backwards,
followed by the untransported composition isomorphism
`DCAG.DerivedExtensionScalarsComp.derivedExtensionScalarsCompIso` of the two germ maps, is
the transport along `DCAG.ModuleSkyscraper.stalkMap_hom_comp`.

This is what lets a chase that meets the transported merge on one side and the untransported one
on the other — the untransported one is what the characterizing equation produces — cancel the
two and keep only the transport.  Stated here, in the module that owns the transport, so that no
consumer converts between the two spellings of the germ map of a composite.

This is `DCAG.DerivedExtensionScalarsComp.compIso_eqToIso_inv_app_comp_compIso_hom_app` at
the two germ maps and `DCAG.ModuleSkyscraper.stalkMap_hom_comp`. -/
theorem derivedStalkExtensionCompIso_inv_app_comp_compIso_hom_app
    (C : DerivedCategory (ModuleCat.{u} (ToType (Z.presheaf.stalk (g (f x)))))) :
    (derivedStalkExtensionCompIso f g x).inv.app C ≫
        (DCAG.DerivedExtensionScalarsComp.derivedExtensionScalarsCompIso
          (g.stalkMap (f x)).hom (f.stalkMap x).hom).hom.app C =
      eqToHom (congrArg (fun φ => (totalDerivedExtensionScalars.{u, u, u} φ).functor.obj C)
        (DCAG.ModuleSkyscraper.stalkMap_hom_comp f g x)) :=
  DCAG.DerivedExtensionScalarsComp.compIso_eqToIso_inv_app_comp_compIso_hom_app
    _ _ _ (DCAG.ModuleSkyscraper.stalkMap_hom_comp f g x) C

/-- **The untransported merge, read as the transported one.**
`derivedStalkExtensionCompIso_inv_app_comp_compIso_hom_app` with the inverse moved to the other
side: the untransported composition isomorphism of the two germ maps is the transported merge
followed by the transport along `DCAG.ModuleSkyscraper.stalkMap_hom_comp`.

This is the direction a chase that opens with the untransported merge on one side and with the
transported one on the other needs.  Stated here, in the module that owns the transport, because
the target of the transported merge is spelled at `(f ≫ g).stalkMap x` and that is not
interchangeable with the germ map at `g (f x)` at the transparency `rw` type-checks its motives
at: a consumer that moved the inverse itself would be rewriting an ill-typed motive. -/
theorem derivedExtensionScalarsCompIso_hom_app_eq
    (C : DerivedCategory (ModuleCat.{u} (ToType (Z.presheaf.stalk (g (f x)))))) :
    (DCAG.DerivedExtensionScalarsComp.derivedExtensionScalarsCompIso
          (g.stalkMap (f x)).hom (f.stalkMap x).hom).hom.app C =
      (derivedStalkExtensionCompIso f g x).hom.app C ≫
        eqToHom (congrArg (fun φ => (totalDerivedExtensionScalars.{u, u, u} φ).functor.obj C)
          (DCAG.ModuleSkyscraper.stalkMap_hom_comp f g x)) :=
  (CategoryTheory.Iso.inv_comp_eq ((derivedStalkExtensionCompIso f g x).app C)).1
    (derivedStalkExtensionCompIso_inv_app_comp_compIso_hom_app f g x C)

end AlgebraicGeometry

end
