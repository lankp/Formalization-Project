/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/InternalHomTensorCurrying.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomVariance
import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# Internal Hom out of a tensor product of presheaves of modules

Let `O` be a presheaf of commutative rings on a category `C` and let `F`, `G`, `H` be
presheaves of `O`-modules. One clause of Stacks 03EO is the currying isomorphism

`Hom_O(F ⊗_O G, H) ≅ Hom_O(F, Hom_O(G, H))`

of presheaves of `O`-modules, where `Hom_O` is the internal Hom presheaf of Stacks 03EM.

The proof is the usual currying of a bilinear map, carried out one slice at a time. A section
of the left-hand side over `U` is a morphism `(F ⊗ G)|_U ⟶ H|_U` on `C/U`; sending it to the
rule which takes `x ∈ F(X)` over `X ⟶ U` and `y ∈ G(Y)` over `Y ⟶ X` to its value on
`F(Y ⟶ X)(x) ⊗ y` produces a section of the right-hand side, and reading the construction
backwards — evaluate at the identity of the slice — inverts it. Both directions are
`O(U)`-linear and compatible with restriction, so they assemble into an isomorphism of
presheaves of modules.

## Main results

* `DCAG.PresheafOfModules.InternalHom.presheafInternalHomTensorIso_natural_left`,
  `..._natural_middle` and `..._natural_right`: its functoriality in the two tensor factors
  (contravariantly) and in the target (covariantly).

## Implementation notes

The tensor product is Mathlib's objectwise monoidal product on presheaves of modules, so a
section of `(F ⊗ G)|_U` over `X ⟶ U` is literally an element of `F(X) ⊗_{O(X)} G(X)` — but
only after unfolding `restrFun`, and that unfolding is not available to instance search or to
`rw`. The slice of a slice makes this acute: a section reached by restricting twice has its
scalars spelled by the index route taken, and the two routes are definitionally but not
syntactically equal.

Rather than relax the ambient transparency, the retyping is **named once** and the whole
development is phrased through those names. `restrSection`/`sectionOfRestr` move a plain
section of `M` over `W` to and from a section of `M|_U` over `h : W ⟶ U`; `ofRestrHom` does the
same for morphisms; and `restrTensorHom` presents a slice-level
morphism out of a restricted tensor product as an honest `LinearMap` on an honest
`TensorProduct`. Each is a definition whose body is its own argument, so the identification is
checked once, at default transparency, where it is available. Downstream every `TensorProduct`
lemma, and `TensorProduct.lift`, applies with no friction, and Mathlib's
`PresheafOfModules.restrictₛₗ` supplies the same service for the restriction of an element.

The one step that needs care even so is the naturality of the isomorphism. The restriction
maps of the internal Hom presheaf are `homRestr`, which is built from `eqToHom` of opaque
`rfl` theorems; instantiating that at the internal Hom presheaf itself and asking the
elaborator to see through it exhausts the heartbeat budget. `homRestr_app_apply` states the
re-indexing generically, where the proof is cheap, and `currySection_homRestr` rewrites with
it instead.

Only the `presheaf_internal_hom_tensor_iso` clause of Stacks 03EO is proved here; the
tensor-Hom adjunction and the sheaf analogues are separate statements. That clause's covering set
is exactly `presheafInternalHomTensorIso`, `..._hom_app`, `..._natural_left`,
`..._natural_middle` and `..._natural_right`, which carry the tag; the retyping helpers and
the slice-level `currySection`/`uncurrySection` layer do not. All five carry the two
independent universes `v` and `u`, with the ring universe `max u v w`, and no narrowing.

## References

* [Stacks Project, Tag 03EO](https://stacks.math.columbia.edu/tag/03EO)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 03EN](https://stacks.math.columbia.edu/tag/03EN)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite

namespace DCAG.PresheafOfModules.InternalHom

universe v u w

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{max u v w})

/-- Iterated restriction of a section. -/
theorem restrictₛₗ_comp_apply (M : _root_.PresheafOfModules.{max u v w} (ringPresheaf O))
    {X Y Z : Cᵒᵖ}
    (i : X ⟶ Y) (j : Y ⟶ Z) (x : M.obj X) :
    M.restrictₛₗ (i ≫ j) x = M.restrictₛₗ j (M.restrictₛₗ i x) :=
  M.map_comp_apply i j x

/-- Restriction of a section is semilinear for the `CommRingCat`-valued structure presheaf. -/
theorem restrictₛₗ_smul (M : _root_.PresheafOfModules.{max u v w} (ringPresheaf O)) {X Y : Cᵒᵖ}
    (f : X ⟶ Y) (r : O.obj X) (m : M.obj X) :
    M.restrictₛₗ f (r • m) = (O.map f).hom r • M.restrictₛₗ f m :=
  M.map_smul f r m

variable (M N : _root_.PresheafOfModules.{max u v w} (ringPresheaf O))

/-- A section of `M` over `W`, read as a section of `M|_U` over `h : W ⟶ U`. -/
noncomputable def restrSection (U : C) {W : C} (h : W ⟶ U) (x : M.obj (op W)) :
    ((restrFun O U).obj M).obj (op (Over.mk h)) := x

/-- A section of `M|_U` over `h : W ⟶ U`, read as a section of `M` over `W`. -/
noncomputable def sectionOfRestr (U : C) {W : C} (h : W ⟶ U)
    (x : ((restrFun O U).obj M).obj (op (Over.mk h))) : M.obj (op W) := x

/-- A linear map of plain sections, read as a map of restricted sections. -/
noncomputable def ofRestrHom (U : C) (V : (Over U)ᵒᵖ)
    (b : M.obj (op V.unop.left) →ₗ[O.obj (op V.unop.left)] N.obj (op V.unop.left)) :
    ((restrFun O U).obj M).obj V ⟶ ((restrFun O U).obj N).obj V :=
  letI : Module ((ORestr O U).obj V) (((restrFun O U).obj M).obj V) :=
    (((restrFun O U).obj M).obj V).isModule
  letI : Module ((ORestr O U).obj V) (((restrFun O U).obj N).obj V) :=
    (((restrFun O U).obj N).obj V).isModule
  letI : AddCommGroup (((restrFun O U).obj M).obj V) :=
    (((restrFun O U).obj M).obj V).isAddCommGroup
  letI : AddCommGroup (((restrFun O U).obj N).obj V) :=
    (((restrFun O U).obj N).obj V).isAddCommGroup
  ConcreteCategory.ofHom (C := ModuleCat ((ORestr O U).obj V)) b

variable (F G H : _root_.PresheafOfModules.{max u v w} (ringPresheaf O)) (U : C)

/-- A slice-level morphism out of a restricted tensor product, retyped at `h : W ⟶ U` as a
linear map on the honest tensor product of the plain sections over `W`. -/
noncomputable def restrTensorHom
    (a : (restrFun O U).obj (F ⊗ G) ⟶ (restrFun O U).obj H) {W : C} (h : W ⟶ U) :
    TensorProduct (O.obj (op W)) (F.obj (op W)) (G.obj (op W)) →ₗ[O.obj (op W)]
      H.obj (op W) :=
  (a.app (op (Over.mk h))).hom

/-- A pure tensor of plain sections over `W`, as a section of `(F ⊗ G)|_U` over `h : W ⟶ U`. -/
noncomputable def restrTmul (U : C) {W : C} (h : W ⟶ U)
    (x : F.obj (op W)) (y : G.obj (op W)) :
    ((restrFun O U).obj (F ⊗ G)).obj (op (Over.mk h)) :=
  x ⊗ₜ[O.obj (op W)] y

/-- Naturality of a slice-level morphism, on pure tensors of plain sections. -/
theorem restrTensorHom_nat
    (a : (restrFun O U).obj (F ⊗ G) ⟶ (restrFun O U).obj H) {W W' : C} (h : W ⟶ U)
    (k : W' ⟶ W) (x : F.obj (op W)) (y : G.obj (op W)) :
    restrTensorHom O F G H U a (k ≫ h)
        (F.restrictₛₗ k.op x ⊗ₜ G.restrictₛₗ k.op y) =
      H.restrictₛₗ k.op (restrTensorHom O F G H U a h (x ⊗ₜ y)) :=
  congrArg (sectionOfRestr O H U (k ≫ h))
    (_root_.PresheafOfModules.naturality_apply a
      ((Over.homMk k : (Over.mk (k ≫ h) : Over U) ⟶ Over.mk h).op)
      (restrTmul O F G U h x y))

/-- The curried map at the second slice depth: over `q : T ⟶ S`, send `y` to the value of
`a` on the restriction of `x` tensored with `y`. -/
noncomputable def curryValueMap
    (a : (restrFun O U).obj (F ⊗ G) ⟶ (restrFun O U).obj H)
    {S : C} (p : S ⟶ U) (x : F.obj (op S)) {T : C} (q : T ⟶ S) :
    G.obj (op T) →ₗ[O.obj (op T)] H.obj (op T) :=
  (restrTensorHom O F G H U a (q ≫ p)).comp
    (TensorProduct.mk (O.obj (op T)) (F.obj (op T)) (G.obj (op T)) (F.restrictₛₗ q.op x))

/-- Unfolding `curryValueMap`: it evaluates `a` on the restriction of `x` tensored with `y`. -/
theorem curryValueMap_apply
    (a : (restrFun O U).obj (F ⊗ G) ⟶ (restrFun O U).obj H)
    {S : C} (p : S ⟶ U) (x : F.obj (op S)) {T : C} (q : T ⟶ S) (y : G.obj (op T)) :
    curryValueMap O F G H U a p x q y =
      restrTensorHom O F G H U a (q ≫ p) (F.restrictₛₗ q.op x ⊗ₜ y) := rfl

/-- `curryValueMap` is additive in the section of `F`. -/
theorem curryValueMap_add_left
    (a : (restrFun O U).obj (F ⊗ G) ⟶ (restrFun O U).obj H)
    {S : C} (p : S ⟶ U) (x x' : F.obj (op S)) {T : C} (q : T ⟶ S) (y : G.obj (op T)) :
    curryValueMap O F G H U a p (x + x') q y =
      curryValueMap O F G H U a p x q y + curryValueMap O F G H U a p x' q y := by
  rw [curryValueMap_apply, curryValueMap_apply, curryValueMap_apply, map_add,
    TensorProduct.add_tmul, map_add]

/-- `curryValueMap` is semilinear in the section of `F`. -/
theorem curryValueMap_smul_left
    (a : (restrFun O U).obj (F ⊗ G) ⟶ (restrFun O U).obj H)
    {S : C} (p : S ⟶ U) (r : O.obj (op S)) (x : F.obj (op S)) {T : C} (q : T ⟶ S)
    (y : G.obj (op T)) :
    curryValueMap O F G H U a p (r • x) q y =
      (O.map q.op).hom r • curryValueMap O F G H U a p x q y := by
  rw [curryValueMap_apply, curryValueMap_apply, restrictₛₗ_smul,
    ← TensorProduct.smul_tmul', map_smul]

/-- `curryValueMap` is compatible with restriction in the second slice. -/
theorem curryValueMap_restrict
    (a : (restrFun O U).obj (F ⊗ G) ⟶ (restrFun O U).obj H)
    {S : C} (p : S ⟶ U) (x : F.obj (op S)) {T T' : C} (q : T ⟶ S) (k : T' ⟶ T)
    (y : G.obj (op T)) :
    curryValueMap O F G H U a p x (k ≫ q) (G.restrictₛₗ k.op y) =
      H.restrictₛₗ k.op (curryValueMap O F G H U a p x q y) := by
  rw [curryValueMap_apply, curryValueMap_apply, Category.assoc, op_comp,
    restrictₛₗ_comp_apply]
  exact restrTensorHom_nat O F G H U a (q ≫ p) k (F.restrictₛₗ q.op x) y

/-- Currying of `a` at a section `x` of `F` over `p : S ⟶ U`: a morphism `G|_S ⟶ H|_S`. -/
noncomputable def currySectionValue
    (a : (restrFun O U).obj (F ⊗ G) ⟶ (restrFun O U).obj H)
    {S : C} (p : S ⟶ U) (x : F.obj (op S)) :
    (restrFun O S).obj G ⟶ (restrFun O S).obj H :=
  _root_.PresheafOfModules.Hom.mk
    (fun Y ↦ ofRestrHom O G H S Y (curryValueMap O F G H U a p x Y.unop.hom))
    (fun {Y Z} f ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
      have h := curryValueMap_restrict O F G H U a p x Y.unop.hom f.unop.left y
      rw [Over.w f.unop] at h
      exact h)

/-- Currying on sections over `p : S ⟶ U`, as an `O(S)`-linear map into the internal Hom. -/
noncomputable def currySectionMap
    (a : (restrFun O U).obj (F ⊗ G) ⟶ (restrFun O U).obj H) {S : C} (p : S ⟶ U) :
    F.obj (op S) →ₗ[O.obj (op S)] (internalHom O G H).obj (op S) where
  toFun x := currySectionValue O F G H U a p x
  map_add' x x' := _root_.PresheafOfModules.hom_ext fun Y ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun y ↦ curryValueMap_add_left O F G H U a p x x' Y.unop.hom y
  map_smul' r x := _root_.PresheafOfModules.hom_ext fun Y ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun y ↦ curryValueMap_smul_left O F G H U a p r x Y.unop.hom y

/-- Restricting an internal-Hom section re-indexes the slice. -/
theorem homRestr_section {T S : C} (k : T ⟶ S)
    (α : (restrFun O S).obj G ⟶ (restrFun O S).obj H) {W : C} (q : W ⟶ T)
    (w : G.obj (op W)) :
    sectionOfRestr O H T q
        (((homRestr O G H k α).app (op (Over.mk q))).hom (restrSection O G T q w)) =
      sectionOfRestr O H S (q ≫ k)
        ((α.app (op (Over.mk (q ≫ k)))).hom (restrSection O G S (q ≫ k) w)) := rfl

/-- Evaluating an internal-Hom section at the identity of its slice, as an `O(S)`-linear
map. -/
noncomputable def evalAtIdLinear (S : C) :
    internalHomObj O G H S →ₗ[O.obj (op S)]
      (G.obj (op S) →ₗ[O.obj (op S)] H.obj (op S)) where
  toFun α := (α.app (op (Over.mk (𝟙 S)))).hom
  map_add' _ _ := rfl
  map_smul' r α := by
    apply LinearMap.ext
    intro y
    change (((α ≫ multEndoHom O H S r).app (op (Over.mk (𝟙 S)))).hom
      (restrSection O G S (𝟙 S) y) : H.obj (op S)) = _
    change fRestr O S r (op (Over.mk (𝟙 S))) •
      ((α.app (op (Over.mk (𝟙 S)))).hom (restrSection O G S (𝟙 S) y) : H.obj (op S)) = _
    have hr : fRestr O S r (op (Over.mk (𝟙 S))) = r := by
      change ((ringPresheaf O).map (𝟙 (op S))).hom r = r
      rw [CategoryTheory.Functor.map_id]
      rfl
    rw [hr]
    rfl

/-- Naturality of a slice-level morphism `G|_S ⟶ H|_S`, on plain sections. -/
theorem restrMorphism_nat {S : C} (α : (restrFun O S).obj G ⟶ (restrFun O S).obj H)
    {T T' : C} (q : T ⟶ S) (k : T' ⟶ T) (y : G.obj (op T)) :
    sectionOfRestr O H S (k ≫ q)
        ((α.app (op (Over.mk (k ≫ q)))).hom
          (restrSection O G S (k ≫ q) (G.restrictₛₗ k.op y))) =
      H.restrictₛₗ k.op
        (sectionOfRestr O H S q ((α.app (op (Over.mk q))).hom (restrSection O G S q y))) :=
  congrArg (sectionOfRestr O H S (k ≫ q))
    (_root_.PresheafOfModules.naturality_apply α
      ((Over.homMk k : (Over.mk (k ≫ q) : Over S) ⟶ Over.mk q).op)
      (restrSection O G S q y))

/-- Restriction along an identity is the identity. -/
theorem restrictₛₗ_id (M : _root_.PresheafOfModules.{max u v w} (ringPresheaf O)) {X : Cᵒᵖ}
    (x : M.obj X) :
    M.restrictₛₗ (𝟙 X) x = x := by
  simp only [_root_.PresheafOfModules.restrictₛₗ_apply]
  exact congrFun (congrArg (fun f ↦ (ModuleCat.Hom.hom f).toFun) (M.map_id X)) x

/-- Generic: applying a re-indexed internal-Hom section. -/
theorem homRestr_app_apply (M N : _root_.PresheafOfModules.{max u v w} (ringPresheaf O))
    {T S : C} (k : T ⟶ S) (φ : (restrFun O S).obj M ⟶ (restrFun O S).obj N)
    (V : (Over T)ᵒᵖ) (w : ((restrFun O T).obj M).obj V) :
    ((homRestr O M N k φ).app V).hom w =
      (φ.app (op (Over.mk (V.unop.hom ≫ k)))).hom w := rfl

/-- Naturality of a morphism of presheaves of modules, in terms of `restrictₛₗ`. -/
theorem naturality_restrictₛₗ {M₁ M₂ : _root_.PresheafOfModules.{max u v w} (ringPresheaf O)}
    (f : M₁ ⟶ M₂) {X Y : Cᵒᵖ} (g : X ⟶ Y) (x : M₁.obj X) :
    f.app Y (M₁.restrictₛₗ g x) = M₂.restrictₛₗ g (f.app X x) :=
  _root_.PresheafOfModules.naturality_apply f g x

end DCAG.PresheafOfModules.InternalHom

end
