/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/GlobalSections/GlobalSectionsRingHomComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsAndPushforward
public import Preliminaries.SitesAndSheaves.GlobalSections.PushforwardTerminalSectionsComposition

/-!
# The ring map on global sections is functorial

A morphism of ringed topoi `f : (Sh(C), O_C) ⟶ (Sh(D), O_D)` induces a ring map
`Γ(D, O_D) ⟶ Γ(C, O_C)`. Let `φ : X ⟶ Y`, `ψ : Y ⟶ Z` and `χ : X ⟶ Z` be morphisms of ringed topoi
and let `τ : φ_* ⋙ ψ_* ⟶ χ_*` be a natural transformation of direct images of modules that lies
over one of direct images of sheaves of sets. Then the ring map of `χ` is the composite of those
of `ψ` and `φ`.

## Main results

* `CategoryTheory.Functor.CorepresentableBy.homEquiv_uniqueUpToIso_hom_comp`: the isomorphism of
  two objects that corepresent a functor carries one corepresentation to the other.
* `DCAG.Cohomology.SiteModules.pushforwardUnitHomEquiv_natTrans`: the bijection
  `Hom(O_D, f_*N) ≃ Hom(O_C, N)` is compatible with `τ`.
* `DCAG.Cohomology.SiteModules.globalSectionsRingHom_natTrans`: the ring map on global sections is
  functorial.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry (RingedTopos)
open DCAG.Sheaves.RingedToposModules
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe w w' w'' v u v' u' v'' u''

namespace CategoryTheory.Functor.CorepresentableBy

/-- If `A` and `A'` corepresent the same functor, then the isomorphism `A ≅ A'` carries one
corepresentation to the other. -/
@[ega "0 8.1.11" "partial"]
theorem homEquiv_uniqueUpToIso_hom_comp {C : Type u} [Category.{v} C] {F : C ⥤ Type v}
    {A A' : C} (e : F.CorepresentableBy A) (e' : F.CorepresentableBy A')
    {Z : C} (h : A' ⟶ Z) :
    e.homEquiv ((e.uniqueUpToIso e').hom ≫ h) = e'.homEquiv h := by
  have h0 : e.homEquiv (e.uniqueUpToIso e').hom = e'.homEquiv (𝟙 A') :=
    e.homEquiv.apply_symm_apply _
  rw [e.homEquiv_comp h, h0, ← e'.homEquiv_comp h (𝟙 A'), Category.id_comp]

end CategoryTheory.Functor.CorepresentableBy

namespace DCAG.Cohomology.SiteModules

section Geometric

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)

/-- The composite of `O_C ≅ f^*O_D` with `h : f^*O_D ⟶ N` is the global section of `N` that
corresponds to the adjoint `O_D ⟶ f_*N` of `h`. -/
theorem pullbackModulesObjUnitIso_hom_comp (N : SheafOfModules.{w} (ringSheaf X.O))
    (h : (f.pullbackModules).obj (SheafOfModules.unit (ringSheaf Y.O)) ⟶ N) :
    (pullbackModulesObjUnitIso f).hom ≫ h =
      (unitTerminalHomEquiv (ringSheaf X.O) N).symm
        (pushforwardModulesUnitHomEquiv f N
          ((pullbackAdjPushforwardModules f).homEquiv _ N h)) :=
  (Functor.CorepresentableBy.coyoneda
    (Opposite.op (SheafOfModules.unit (ringSheaf X.O)))).homEquiv_uniqueUpToIso_hom_comp
      (pullbackModulesObjUnitCorepresentableBy f) h

/-- On global sections of the underlying sheaves of sets the bijection `Hom(O_D, f_*N) ≃ Hom(O_C,
N)` is `MorphismOfTopoi.pushforwardTerminalHomEquiv`. -/
theorem unitTerminalHomEquiv_pushforwardUnitHomEquiv
    (N : SheafOfModules.{w} (ringSheaf X.O))
    (b : SheafOfModules.unit (ringSheaf Y.O) ⟶ (pushforwardModules f).obj N) :
    unitTerminalHomEquiv (ringSheaf X.O) N (pushforwardUnitHomEquiv f N b) =
      pushforwardModulesUnitHomEquiv f N b := by
  rw [pushforwardUnitHomEquiv_apply, pullbackModulesObjUnitIso_hom_comp f N
    (((pullbackAdjPushforwardModules f).homEquiv _ N).symm b), Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The canonical morphism `O_D ⟶ f_*O_C` corresponds to the identity of `O_C`. -/
private theorem pushforwardUnitHomEquiv_pushforwardUnitSection :
    pushforwardUnitHomEquiv f (SheafOfModules.unit (ringSheaf X.O))
      (pushforwardUnitSection f) = 𝟙 _ :=
  Equiv.apply_symm_apply _ _

end Geometric

section Composition

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
    {Z : RingedTopos.{v'', u'', w''}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (φ : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)
  (ψ : DCAG.Sheaves.RingedToposModules.RingedToposHom Y Z)
  (χ : DCAG.Sheaves.RingedToposModules.RingedToposHom X Z)
  (τ₀ : φ.toToposHom.pushforward ⋙ ψ.toToposHom.pushforward ⟶ χ.toToposHom.pushforward)
  (τ : pushforwardModules φ ⋙ pushforwardModules ψ ⟶ pushforwardModules χ)
  (hτ : ∀ N : SheafOfModules.{w} (ringSheaf X.O),
    (Sheaf.moduleSheafFunctor (ringSheaf Z.O)).map (τ.app N) =
      τ₀.app (Sheaf.moduleSheaf (ringSheaf X.O) N))

include hτ

/-- The bijection for `χ`, applied to `b : O_Z ⟶ ψ_*φ_*N` followed by `τ`, is the bijection for `ψ`
followed by the one for `φ`, applied to `b`. -/
theorem pushforwardUnitHomEquiv_natTrans (N : SheafOfModules.{w} (ringSheaf X.O))
    (b : SheafOfModules.unit (ringSheaf Z.O) ⟶
      (pushforwardModules ψ).obj ((pushforwardModules φ).obj N)) :
    pushforwardUnitHomEquiv χ N (b ≫ τ.app N) =
      pushforwardUnitHomEquiv φ N
        (pushforwardUnitHomEquiv ψ ((pushforwardModules φ).obj N) b) := by
  refine (unitTerminalHomEquiv (ringSheaf X.O) N).injective ?_
  rw [unitTerminalHomEquiv_pushforwardUnitHomEquiv,
    unitTerminalHomEquiv_pushforwardUnitHomEquiv]
  have hL : pushforwardModulesUnitHomEquiv χ N (b ≫ τ.app N) =
      χ.toToposHom.pushforwardTerminalHomEquiv (Sheaf.moduleSheaf (ringSheaf X.O) N)
        (unitTerminalHomEquiv (ringSheaf Z.O) ((pushforwardModules χ).obj N)
          (b ≫ τ.app N)) := rfl
  have hR : pushforwardModulesUnitHomEquiv φ N
        (pushforwardUnitHomEquiv ψ ((pushforwardModules φ).obj N) b) =
      φ.toToposHom.pushforwardTerminalHomEquiv (Sheaf.moduleSheaf (ringSheaf X.O) N)
        (unitTerminalHomEquiv (ringSheaf Y.O) ((pushforwardModules φ).obj N)
          (pushforwardUnitHomEquiv ψ ((pushforwardModules φ).obj N) b)) := rfl
  rw [hL, hR, unitTerminalHomEquiv_pushforwardUnitHomEquiv]
  have hI : pushforwardModulesUnitHomEquiv ψ ((pushforwardModules φ).obj N) b =
      ψ.toToposHom.pushforwardTerminalHomEquiv
          (Sheaf.moduleSheaf (ringSheaf Y.O) ((pushforwardModules φ).obj N))
        (unitTerminalHomEquiv (ringSheaf Z.O)
          ((pushforwardModules ψ).obj ((pushforwardModules φ).obj N)) b) := rfl
  rw [hI, unitTerminalHomEquiv_comp, hτ N]
  exact MorphismOfTopoi.pushforwardTerminalHomEquiv_natTrans φ.toToposHom ψ.toToposHom
    χ.toToposHom τ₀ (Sheaf.moduleSheaf (ringSheaf X.O) N) _

/-- The canonical morphism `O_Z ⟶ ψ_*O_Y`, followed by the direct image of `O_Y ⟶ φ_*O_X` and by
`τ`, is the canonical morphism `O_Z ⟶ χ_*O_X`. -/
theorem pushforwardUnitSection_natTrans :
    pushforwardUnitSection ψ ≫
        (pushforwardModules ψ).map (pushforwardUnitSection φ) ≫
        τ.app (SheafOfModules.unit (ringSheaf X.O)) =
      pushforwardUnitSection χ := by
  refine (pushforwardUnitHomEquiv χ (SheafOfModules.unit (ringSheaf X.O))).injective ?_
  rw [pushforwardUnitHomEquiv_pushforwardUnitSection, ← Category.assoc,
    pushforwardUnitHomEquiv_natTrans φ ψ χ τ₀ τ hτ,
    pushforwardUnitHomEquiv_comp ψ (pushforwardUnitSection φ) (pushforwardUnitSection ψ),
    pushforwardUnitHomEquiv_pushforwardUnitSection, Category.id_comp,
    pushforwardUnitHomEquiv_pushforwardUnitSection]

/-- If a natural transformation `τ : φ_* ⋙ ψ_* ⟶ χ_*` of direct images of modules lies over one of
direct images of sheaves of sets, then the ring map `Γ(Z, O_Z) ⟶ Γ(X, O_X)` of `χ` is the composite
of those of `ψ` and `φ`. -/
theorem globalSectionsRingHom_natTrans :
    globalSectionsRingHom χ = (globalSectionsRingHom φ).comp (globalSectionsRingHom ψ) := by
  refine RingHom.ext fun a ↦ (unitEndEquiv (ringSheaf X.O)).injective ?_
  change unitEnd (ringSheaf X.O) (globalSectionsRingHom χ a) =
    unitEnd (ringSheaf X.O) (globalSectionsRingHom φ (globalSectionsRingHom ψ a))
  rw [unitEnd_globalSectionsRingHom, unitEnd_globalSectionsRingHom, pushforwardUnitEndMap_eq,
    pushforwardUnitEndMap_eq, unitEnd_globalSectionsRingHom, pushforwardUnitEndMap_eq,
    ← pushforwardUnitHomEquiv_comp ψ (pushforwardUnitSection φ)
      (unitEnd (ringSheaf Z.O) a ≫ pushforwardUnitSection ψ),
    ← pushforwardUnitHomEquiv_natTrans φ ψ χ τ₀ τ hτ]
  simp only [Category.assoc, pushforwardUnitSection_natTrans φ ψ χ τ₀ τ hτ]

end Composition

end DCAG.Cohomology.SiteModules
