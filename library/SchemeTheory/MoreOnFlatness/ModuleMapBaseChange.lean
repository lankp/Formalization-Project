/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/ModuleMapBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.MoreOnFlatness.BaseChangeTransition

/-!
# Base changes of a homomorphism of quasi-coherent modules

Let $f : X → S$ be a morphism of schemes and let $u : F → G$ be a homomorphism of quasi-coherent
$\mathcal O_X$-modules. For a scheme $T$ over $S$ let $u_T$ be the pullback of $u$ to $X ×_S T$. The
conditions that $u_T$ is an isomorphism, surjective or zero are stable under base change $T' → T$.

## Main definitions

* `DCAG.Flatness.ModuleMapBaseChangeSituation`: the data $f$ and $u$
* `DCAG.Flatness.ModuleMapBaseChangeSituation.baseChangeMap`: the map $u_T$
* `DCAG.Flatness.ModuleMapBaseChangeSituation.isomorphismFunctor`: the functor of the schemes $T$
  such that $u_T$ is an isomorphism

## Main results

* `DCAG.Flatness.ModuleMapBaseChangeSituation.isIsomorphismAfterBaseChange_of_hom`,
  `isSurjectiveAfterBaseChange_of_hom` and `isZeroAfterBaseChange_of_hom`: the stability of the
  three conditions

## References

* [Stacks Project, Tag 05MH](https://stacks.math.columbia.edu/tag/05MH)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Flatness

/-- A morphism of schemes `f : X ⟶ S` and a homomorphism of quasi-coherent modules on `X`. -/
@[stacks 05MH "the situation"]
structure ModuleMapBaseChangeSituation where
  /-- The base scheme. -/
  S : Scheme.{u}
  /-- The source scheme. -/
  X : Scheme.{u}
  /-- The structure morphism. -/
  f : X ⟶ S
  /-- The source module. -/
  F : X.Modules
  /-- The target module. -/
  G : X.Modules
  /-- The homomorphism whose base changes are tested. -/
  hom : F ⟶ G
  [isQuasicoherentF : F.IsQuasicoherent]
  [isQuasicoherentG : G.IsQuasicoherent]

namespace ModuleMapBaseChangeSituation

attribute [instance] isQuasicoherentF isQuasicoherentG

/-- The base change `X ×_S T`. -/
@[stacks 05MH "the base-changed scheme"]
noncomputable abbrev baseChange (D : ModuleMapBaseChangeSituation.{u}) (T : Over D.S) :
    Scheme.{u} :=
  pullback D.f T.hom

/-- The pullback of the homomorphism to `X ×_S T`. -/
@[stacks 05MH "the base-changed homomorphism"]
noncomputable def baseChangeMap (D : ModuleMapBaseChangeSituation.{u}) (T : Over D.S) :
    (Scheme.Modules.pullback (pullback.fst D.f T.hom)).obj D.F ⟶
      (Scheme.Modules.pullback (pullback.fst D.f T.hom)).obj D.G :=
  (Scheme.Modules.pullback (pullback.fst D.f T.hom)).map D.hom

/-- The pullback of the homomorphism to `X ×_S T` is an isomorphism. -/
@[stacks 05MH "the isomorphism condition"]
abbrev IsIsomorphismAfterBaseChange (D : ModuleMapBaseChangeSituation.{u}) (T : Over D.S) :
    Prop :=
  IsIso (D.baseChangeMap T)

/-- The pullback of the homomorphism to `X ×_S T` is surjective. -/
@[stacks 05MH "the surjectivity condition"]
abbrev IsSurjectiveAfterBaseChange (D : ModuleMapBaseChangeSituation.{u}) (T : Over D.S) :
    Prop :=
  Epi (D.baseChangeMap T)

/-- The pullback of the homomorphism to `X ×_S T` is zero. -/
@[stacks 05MH "the zero condition"]
abbrev IsZeroAfterBaseChange (D : ModuleMapBaseChangeSituation.{u}) (T : Over D.S) : Prop :=
  D.baseChangeMap T = 0

/-- The morphism `X ×_S T' ⟶ X ×_S T` induced by a morphism `T' ⟶ T` over `S`. -/
noncomputable abbrev baseChangeTransition (D : ModuleMapBaseChangeSituation.{u})
    {T T' : Over D.S} (g : T' ⟶ T) : D.baseChange T' ⟶ D.baseChange T :=
  DCAG.BaseChange.transition D.f g

/-- The morphism `X ×_S T' ⟶ X ×_S T` is a morphism over `X`. -/
@[simp]
theorem baseChangeTransition_comp_fst (D : ModuleMapBaseChangeSituation.{u}) {T T' : Over D.S}
    (g : T' ⟶ T) :
    D.baseChangeTransition g ≫ pullback.fst D.f T.hom = pullback.fst D.f T'.hom :=
  DCAG.BaseChange.transition_comp_fst D.f g

/-- If `T' ⟶ T` is flat, then so is `X ×_S T' ⟶ X ×_S T`. -/
theorem baseChangeTransition_flat (D : ModuleMapBaseChangeSituation.{u}) {T T' : Over D.S}
    (g : T' ⟶ T) (hg : Flat g.left) : Flat (D.baseChangeTransition g) :=
  DCAG.BaseChange.transition_flat D.f g hg

/-- The pullback to `X ×_S T'` is the pullback to `X ×_S T` followed by the pullback along
`X ×_S T' ⟶ X ×_S T`. -/
noncomputable def baseChangeTransitionIso (D : ModuleMapBaseChangeSituation.{u})
    {T T' : Over D.S} (g : T' ⟶ T) :
    Scheme.Modules.pullback (pullback.fst D.f T.hom) ⋙
        Scheme.Modules.pullback (D.baseChangeTransition g) ≅
      Scheme.Modules.pullback (pullback.fst D.f T'.hom) :=
  Scheme.Modules.pullbackComp (D.baseChangeTransition g) (pullback.fst D.f T.hom) ≪≫
    Scheme.Modules.pullbackCongr (D.baseChangeTransition_comp_fst g)

/-- The pullback of `u_T` along `X ×_S T' ⟶ X ×_S T` is `u_{T'}`. -/
theorem baseChangeMap_transition_naturality (D : ModuleMapBaseChangeSituation.{u})
    {T T' : Over D.S} (g : T' ⟶ T) :
    (D.baseChangeTransitionIso g).hom.app D.F ≫ D.baseChangeMap T' =
      (Scheme.Modules.pullback (D.baseChangeTransition g)).map (D.baseChangeMap T) ≫
        (D.baseChangeTransitionIso g).hom.app D.G :=
  ((D.baseChangeTransitionIso g).hom.naturality D.hom).symm

/-- If `u_T` is an isomorphism and `T' ⟶ T` is a morphism over `S`, then `u_{T'}` is an isomorphism.
-/
@[stacks 05MH "functoriality of the isomorphism condition"]
theorem isIsomorphismAfterBaseChange_of_hom (D : ModuleMapBaseChangeSituation.{u})
    {T T' : Over D.S} (g : T' ⟶ T) (h : D.IsIsomorphismAfterBaseChange T) :
    D.IsIsomorphismAfterBaseChange T' := by
  have : IsIso (D.baseChangeMap T) := h
  refine (isIso_comp_left_iff ((D.baseChangeTransitionIso g).hom.app D.F) _).1 ?_
  rw [D.baseChangeMap_transition_naturality g]
  infer_instance

/-- If `u_T` is surjective and `T' ⟶ T` is a morphism over `S`, then `u_{T'}` is surjective. -/
@[stacks 05MH "functoriality of the surjectivity condition"]
theorem isSurjectiveAfterBaseChange_of_hom (D : ModuleMapBaseChangeSituation.{u})
    {T T' : Over D.S} (g : T' ⟶ T) (h : D.IsSurjectiveAfterBaseChange T) :
    D.IsSurjectiveAfterBaseChange T' := by
  have : Epi (D.baseChangeMap T) := h
  refine (epi_comp_iff_of_epi ((D.baseChangeTransitionIso g).hom.app D.F) _).1 ?_
  rw [D.baseChangeMap_transition_naturality g]
  infer_instance

/-- If `u_T` is zero and `T' ⟶ T` is a morphism over `S`, then `u_{T'}` is zero. -/
@[stacks 05MH "functoriality of the zero condition"]
theorem isZeroAfterBaseChange_of_hom (D : ModuleMapBaseChangeSituation.{u}) {T T' : Over D.S}
    (g : T' ⟶ T) (h : D.IsZeroAfterBaseChange T) : D.IsZeroAfterBaseChange T' := by
  refine (cancel_epi ((D.baseChangeTransitionIso g).hom.app D.F)).1 ?_
  rw [D.baseChangeMap_transition_naturality g, h]
  simp

/-- The functor on schemes over `S` whose value at `T` is a point if `u_T` is an isomorphism and
empty otherwise. -/
@[stacks 05MH "the isomorphism functor"]
noncomputable def isomorphismFunctor (D : ModuleMapBaseChangeSituation.{u}) :
    (Over D.S)ᵒᵖ ⥤ Type where
  obj T := PLift (D.IsIsomorphismAfterBaseChange T.unop)
  map g := ↾fun h ↦ ⟨D.isIsomorphismAfterBaseChange_of_hom g.unop h.down⟩
  map_id T := by ext h; exact Subsingleton.elim _ _
  map_comp g h := by ext x; exact Subsingleton.elim _ _

/-- The values of the isomorphism functor have at most one element. -/
instance isomorphismFunctor_obj_subsingleton (D : ModuleMapBaseChangeSituation.{u})
    (T : (Over D.S)ᵒᵖ) : Subsingleton (D.isomorphismFunctor.obj T) :=
  inferInstanceAs (Subsingleton (PLift (D.IsIsomorphismAfterBaseChange T.unop)))

/-- The value of the isomorphism functor at `T` is nonempty if and only if `u_T` is an isomorphism.
-/
@[simp]
theorem isomorphismFunctor_obj_nonempty_iff (D : ModuleMapBaseChangeSituation.{u})
    (T : Over D.S) :
    Nonempty (D.isomorphismFunctor.obj (op T)) ↔ D.IsIsomorphismAfterBaseChange T :=
  ⟨fun ⟨⟨h⟩⟩ ↦ h, fun h ↦ ⟨⟨h⟩⟩⟩

end ModuleMapBaseChangeSituation

end DCAG.Flatness

end
