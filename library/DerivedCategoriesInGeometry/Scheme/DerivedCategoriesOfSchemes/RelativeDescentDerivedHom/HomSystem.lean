/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentDerivedHom/HomSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfect
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity

/-!
# The system of morphism groups in the relative descent situation

In a relative descent situation (`AlgebraicGeometry.RelativeDescentSituation`, [Stacks, Tag 0DI6])
`S = lim S_i` is a limit with affine transition morphisms, `X₀ ⟶ S₀` is flat of finite presentation,
`X_i = S_i ×_{S₀} X₀` and `X = S ×_{S₀} X₀`. Let `K₀` and `L₀` be objects of `D(𝒪_{X₀})` with
derived pullbacks `K_i`, `L_i`, `K`, `L`. The groups `Hom(K_i, L_i)` form a system with a map to
`Hom(K, L)`. Restriction to a quasi-compact open of `X₀` is a map of such systems.

## Main definitions

* `DCAG.DerivedPullback.schemeFactorHom`: the map `Hom(Lg^* K, Lg^* L) → Hom(Lk^* K, Lk^* L)` of a
  factorization `f ≫ g = k`.
* `DCAG.DerivedPullback.schemeFactorSquareHom`: the map
  `Hom(Lg^* K, Lg^* L) → Hom(Le^* Lι^* K, Le^* Lι^* L)` of a commutative square `r ≫ g = e ≫ ι`.
* `AlgebraicGeometry.RelativeDescentSituation.homFunctor`,
  `AlgebraicGeometry.RelativeDescentSituation.homCocone`: the system of the groups `Hom(K_i, L_i)`
  and its map to `Hom(K, L)`.
* `AlgebraicGeometry.RelativeDescentSituation.HomDescent`: the map `colim Hom(K_i, L_i) → Hom(K, L)`
  is bijective.
* `AlgebraicGeometry.RelativeDescentSituation.restrict`: the restriction to a quasi-compact open of
  `X₀`.

## References

* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical)
open DCAG.Cohomology.DerivedPushforwardAssociativity (derivedPullbackCompIsoCanonical_assoc
  derivedPullbackIdIso derivedPullbackCompIsoCanonical_id_comp)

attribute [local instance] HasDerivedCategory.standard

universe v u

namespace DCAG.DerivedPullback

/-! ### Derived pullback along a factorization -/

section RingedSpaces

variable {V W X Y Z : RingedSpace.{u, u}}

/-- The isomorphism `Lg^* ⋙ Lf^* ≅ Lk^*` for `f ≫ g = k`. -/
def factorIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ (k : X ⟶ Z), f ≫ g = k →
      (derivedPullback g ⋙ derivedPullback f ≅ derivedPullback k)
  | _, rfl => derivedPullbackCompIsoCanonical f g

/-- The map `Hom(Lg^* K, Lg^* L) → Hom(Lk^* K, Lk^* L)` for `f ≫ g = k`, given by `Lf^*`. -/
def factorHom (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z)))
    (φ : (derivedPullback g).obj K ⟶ (derivedPullback g).obj L) :
    (derivedPullback k).obj K ⟶ (derivedPullback k).obj L :=
  ((factorIso f g k h).app K).homCongr ((factorIso f g k h).app L) ((derivedPullback f).map φ)

/-- The isomorphisms `factorIso` satisfy the cocycle identity. -/
theorem factorIso_assoc (p : V ⟶ W) (t : W ⟶ Y) (a : Y ⟶ Z) (b : W ⟶ Z) (q : V ⟶ Y) (c : V ⟶ Z)
    (hb : t ≫ a = b) (hq : p ≫ t = q) (hc : q ≫ a = c) (hpb : p ≫ b = c)
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z))) :
    (factorIso p t q hq).app ((derivedPullback a).obj M) ≪≫ (factorIso q a c hc).app M =
      (derivedPullback p).mapIso ((factorIso t a b hb).app M) ≪≫
        (factorIso p b c hpb).app M := by
  subst hb; subst hq; subst hc
  refine Iso.ext ?_
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  exact DCAG.Cohomology.DerivedPushforwardAssociativity.derivedPullbackCompIsoCanonical_assoc_app
    p t a M

/-- For `c = p ≫ t ≫ a` the map of `p ≫ t = q` corresponds to the map of `p ≫ b = c` under the
isomorphisms for `q ≫ a = c` and `t ≫ a = b`. -/
private theorem homCongr_factorIso_factorHom (p : V ⟶ W) (t : W ⟶ Y) (a : Y ⟶ Z) (b : W ⟶ Z)
    (q : V ⟶ Y) (c : V ⟶ Z) (hb : t ≫ a = b) (hq : p ≫ t = q) (hc : q ≫ a = c)
    (hpb : p ≫ b = c) (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z)))
    (ψ : (derivedPullback t).obj ((derivedPullback a).obj K) ⟶
      (derivedPullback t).obj ((derivedPullback a).obj L)) :
    ((factorIso q a c hc).app K).homCongr ((factorIso q a c hc).app L)
        (factorHom p t q hq ((derivedPullback a).obj K) ((derivedPullback a).obj L) ψ) =
      factorHom p b c hpb K L
        (((factorIso t a b hb).app K).homCongr ((factorIso t a b hb).app L) ψ) := by
  have hK := congrArg Iso.inv (factorIso_assoc p t a b q c hb hq hc hpb K)
  have hL := congrArg Iso.hom (factorIso_assoc p t a b q c hb hq hc hpb L)
  simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_inv] at hK hL
  simp only [factorHom, Iso.homCongr_apply, Functor.map_comp, Category.assoc]
  rw [← hL, reassoc_of% hK]

/-- The maps `factorHom` compose. -/
theorem factorHom_comp (p : V ⟶ W) (t : W ⟶ Y) (a : Y ⟶ Z) (b : W ⟶ Z) (q : V ⟶ Y) (c : V ⟶ Z)
    (hb : t ≫ a = b) (hq : p ≫ t = q) (hc : q ≫ a = c) (hpb : p ≫ b = c)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z)))
    (φ : (derivedPullback a).obj K ⟶ (derivedPullback a).obj L) :
    factorHom p b c hpb K L (factorHom t a b hb K L φ) = factorHom q a c hc K L φ := by
  have h := homCongr_factorIso_factorHom p t a b q c hb hq hc hpb K L ((derivedPullback t).map φ)
  have nat : factorHom p t q hq ((derivedPullback a).obj K) ((derivedPullback a).obj L)
      ((derivedPullback t).map φ) = (derivedPullback q).map φ := by
    rw [factorHom, Iso.homCongr_apply, Iso.inv_comp_eq]
    exact (factorIso p t q hq).hom.naturality φ
  rw [nat] at h
  exact h.symm

/-- If `m ≫ v = w ≫ φ` and `u ≫ w = 𝟙`, then `u ≫ m ≫ v ≫ 𝟙 = φ`. -/
private theorem comp_three_comp_id {E : Type*} [Category E] {A B C D : E}
    {u : A ⟶ B} {m : B ⟶ C} {v : C ⟶ D} {w : B ⟶ A} {φ : A ⟶ D}
    (h1 : m ≫ v = w ≫ φ) (h2 : u ≫ w = 𝟙 A) :
    u ≫ m ≫ v ≫ 𝟙 D = φ := by
  rw [Category.comp_id, h1, ← Category.assoc, h2, Category.id_comp]

/-- The isomorphism `factorIso` of `𝟙 ≫ a = a` is the composition isomorphism. -/
theorem factorIso_id (a : X ⟶ Z) (h : 𝟙 X ≫ a = a) :
    factorIso (𝟙 X) a a h = derivedPullbackCompIsoCanonical (𝟙 X) a :=
  rfl

/-- The map `factorHom` of a factorization `𝟙 ≫ a = a` is the identity. -/
theorem factorHom_id {f : X ⟶ X} (hf : f = 𝟙 X) (a : X ⟶ Z) (h : f ≫ a = a)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z)))
    (φ : (derivedPullback a).obj K ⟶ (derivedPullback a).obj L) :
    factorHom f a a h K L φ = φ := by
  subst hf
  simp only [factorHom, factorIso_id, derivedPullbackCompIsoCanonical_id_comp,
    Iso.homCongr_apply, Iso.app_inv, Iso.app_hom, Iso.trans_inv, Iso.trans_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.rightUnitor_inv_app, Functor.rightUnitor_hom_app,
    Category.id_comp]
  exact comp_three_comp_id ((derivedPullbackIdIso X).hom.naturality φ)
    ((derivedPullbackIdIso X).inv_hom_id_app _)

end RingedSpaces

/-! ### Derived pullback along a factorization of morphisms of schemes -/

section Schemes

variable {V W X Y Z : Scheme.{u}}

/-- The isomorphism `Lg^* ⋙ Lf^* ≅ Lk^*` for morphisms of schemes with `f ≫ g = k`. -/
def schemeFactorIso (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k) :
    derivedPullback g.toLRSHom.toShHom ⋙ derivedPullback f.toLRSHom.toShHom ≅
      derivedPullback k.toLRSHom.toShHom :=
  factorIso f.toLRSHom.toShHom g.toLRSHom.toShHom k.toLRSHom.toShHom
    (congrArg (fun m : X ⟶ Z ↦ m.toLRSHom.toShHom) h)

/-- The map `Hom(Lg^* K, Lg^* L) → Hom(Lk^* K, Lk^* L)` for morphisms of schemes with `f ≫ g = k`.
-/
def schemeFactorHom (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)))
    (φ : (derivedPullback g.toLRSHom.toShHom).obj K ⟶
      (derivedPullback g.toLRSHom.toShHom).obj L) :
    (derivedPullback k.toLRSHom.toShHom).obj K ⟶ (derivedPullback k.toLRSHom.toShHom).obj L :=
  ((schemeFactorIso f g k h).app K).homCongr ((schemeFactorIso f g k h).app L)
    ((derivedPullback f.toLRSHom.toShHom).map φ)

/-- The maps `schemeFactorHom` compose. -/
theorem schemeFactorHom_comp (p : V ⟶ W) (t : W ⟶ Y) (a : Y ⟶ Z) (b : W ⟶ Z) (q : V ⟶ Y)
    (c : V ⟶ Z) (hb : t ≫ a = b) (hq : p ≫ t = q) (hc : q ≫ a = c) (hpb : p ≫ b = c)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)))
    (φ : (derivedPullback a.toLRSHom.toShHom).obj K ⟶
      (derivedPullback a.toLRSHom.toShHom).obj L) :
    schemeFactorHom p b c hpb K L (schemeFactorHom t a b hb K L φ) =
      schemeFactorHom q a c hc K L φ :=
  factorHom_comp p.toLRSHom.toShHom t.toLRSHom.toShHom a.toLRSHom.toShHom b.toLRSHom.toShHom
    q.toLRSHom.toShHom c.toLRSHom.toShHom (congrArg (fun m : W ⟶ Z ↦ m.toLRSHom.toShHom) hb)
    (congrArg (fun m : V ⟶ Y ↦ m.toLRSHom.toShHom) hq)
    (congrArg (fun m : V ⟶ Z ↦ m.toLRSHom.toShHom) hc)
    (congrArg (fun m : V ⟶ Z ↦ m.toLRSHom.toShHom) hpb) K L φ

/-- The map `schemeFactorHom` of a factorization `𝟙 ≫ a = a` is the identity. -/
theorem schemeFactorHom_id {f : X ⟶ X} (hf : f = 𝟙 X) (a : X ⟶ Z) (h : f ≫ a = a)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)))
    (φ : (derivedPullback a.toLRSHom.toShHom).obj K ⟶
      (derivedPullback a.toLRSHom.toShHom).obj L) :
    schemeFactorHom f a a h K L φ = φ :=
  factorHom_id (by subst hf; rfl) a.toLRSHom.toShHom
    (congrArg (fun m : X ⟶ Z ↦ m.toLRSHom.toShHom) h) K L φ

end Schemes

/-! ### Derived pullback around a commutative square of ringed spaces -/

section SquareRingedSpaces

variable {V V' W W' X Y Z : RingedSpace.{u, u}}

/-- The bijection `Hom(Lf^* Lg^* K, Lf^* Lg^* L) ≃ Hom(Lk^* K, Lk^* L)` for `f ≫ g = k`. -/
def factorEquiv (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z))) :
    ((derivedPullback f).obj ((derivedPullback g).obj K) ⟶
        (derivedPullback f).obj ((derivedPullback g).obj L)) ≃
      ((derivedPullback k).obj K ⟶ (derivedPullback k).obj L) :=
  ((factorIso f g k h).app K).homCongr ((factorIso f g k h).app L)

/-- For `c = p ≫ t ≫ a` the map of `p ≫ t = q` corresponds to the map of `p ≫ b = c` under the
bijections for `q ≫ a = c` and `t ≫ a = b`. -/
theorem factorEquiv_factorHom (p : V ⟶ W) (t : W ⟶ Y) (a : Y ⟶ Z) (b : W ⟶ Z) (q : V ⟶ Y)
    (c : V ⟶ Z) (hb : t ≫ a = b) (hq : p ≫ t = q) (hc : q ≫ a = c) (hpb : p ≫ b = c)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z)))
    (ψ : (derivedPullback t).obj ((derivedPullback a).obj K) ⟶
      (derivedPullback t).obj ((derivedPullback a).obj L)) :
    factorEquiv q a c hc K L
        (factorHom p t q hq ((derivedPullback a).obj K) ((derivedPullback a).obj L) ψ) =
      factorHom p b c hpb K L (factorEquiv t a b hb K L ψ) :=
  homCongr_factorIso_factorHom p t a b q c hb hq hc hpb K L ψ

/-- The isomorphism `Lι^* ⋙ Le^* ≅ Lg^* ⋙ Lr^*` of a commutative square `r ≫ g = e ≫ ι`. -/
def factorSquareIso (r : V ⟶ W) (g : W ⟶ Z) (e : V ⟶ Y) (ι : Y ⟶ Z) (h : r ≫ g = e ≫ ι) :
    derivedPullback ι ⋙ derivedPullback e ≅ derivedPullback g ⋙ derivedPullback r :=
  factorIso e ι (e ≫ ι) rfl ≪≫ (factorIso r g (e ≫ ι) h).symm

/-- The map `Hom(Lg^* K, Lg^* L) → Hom(Le^* Lι^* K, Le^* Lι^* L)` of a commutative square
`r ≫ g = e ≫ ι`, given by `Lr^*`. -/
def factorSquareHom (r : V ⟶ W) (g : W ⟶ Z) (e : V ⟶ Y) (ι : Y ⟶ Z) (h : r ≫ g = e ≫ ι)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z)))
    (φ : (derivedPullback g).obj K ⟶ (derivedPullback g).obj L) :
    (derivedPullback e).obj ((derivedPullback ι).obj K) ⟶
      (derivedPullback e).obj ((derivedPullback ι).obj L) :=
  (factorEquiv e ι (e ≫ ι) rfl K L).symm (factorHom r g (e ≫ ι) h K L φ)

/-- The map `factorSquareHom` is `Lr^*` followed by conjugation with `factorSquareIso`. -/
theorem factorSquareHom_eq (r : V ⟶ W) (g : W ⟶ Z) (e : V ⟶ Y) (ι : Y ⟶ Z) (h : r ≫ g = e ≫ ι)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z)))
    (φ : (derivedPullback g).obj K ⟶ (derivedPullback g).obj L) :
    factorSquareHom r g e ι h K L φ =
      (factorSquareIso r g e ι h).hom.app K ≫ (derivedPullback r).map φ ≫
        (factorSquareIso r g e ι h).inv.app L := by
  simp only [factorSquareHom, factorSquareIso, factorEquiv, factorHom, Iso.homCongr_symm,
    Iso.homCongr_apply, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv,
    NatTrans.comp_app, Iso.app_hom, Iso.app_inv, Category.assoc]

/-- The maps `factorHom` and `factorSquareHom` commute for two squares `r ≫ g = e ≫ ι` and
`r' ≫ g' = e' ≫ ι` with `s ≫ e = e'`, `t ≫ g = g'` and `s ≫ r = r' ≫ t`. -/
theorem factorHom_factorSquareHom (r : V ⟶ W) (g : W ⟶ Z) (e : V ⟶ Y) (ι : Y ⟶ Z) (s : V' ⟶ V)
    (t : W' ⟶ W) (r' : V' ⟶ W') (g' : W' ⟶ Z) (e' : V' ⟶ Y) (h : r ≫ g = e ≫ ι)
    (h' : r' ≫ g' = e' ≫ ι) (hse : s ≫ e = e') (ht : t ≫ g = g') (hsr : s ≫ r = r' ≫ t)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z)))
    (φ : (derivedPullback g).obj K ⟶ (derivedPullback g).obj L) :
    factorHom s e e' hse ((derivedPullback ι).obj K) ((derivedPullback ι).obj L)
        (factorSquareHom r g e ι h K L φ) =
      factorSquareHom r' g' e' ι h' K L (factorHom t g g' ht K L φ) := by
  have hpb : s ≫ e ≫ ι = e' ≫ ι := by rw [← Category.assoc, hse]
  have hc : (r' ≫ t) ≫ g = e' ≫ ι := by rw [Category.assoc, ht, h']
  apply (factorEquiv e' ι (e' ≫ ι) rfl K L).injective
  simp only [factorSquareHom]
  rw [factorEquiv_factorHom s e ι (e ≫ ι) e' (e' ≫ ι) rfl hse rfl hpb K L,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    factorHom_comp s r g (e ≫ ι) (r' ≫ t) (e' ≫ ι) h hsr hc hpb K L φ,
    factorHom_comp r' t g g' (r' ≫ t) (e' ≫ ι) ht rfl hc h' K L φ]

end SquareRingedSpaces

/-! ### Derived pullback around a commutative square of schemes -/

section SquareSchemes

variable {V V' W W' Y Z : Scheme.{u}}

/-- The isomorphism `Lι^* ⋙ Le^* ≅ Lg^* ⋙ Lr^*` of a commutative square of schemes `r ≫ g = e ≫ ι`.
-/
def schemeFactorSquareIso (r : V ⟶ W) (g : W ⟶ Z) (e : V ⟶ Y) (ι : Y ⟶ Z)
    (h : r ≫ g = e ≫ ι) :
    derivedPullback ι.toLRSHom.toShHom ⋙ derivedPullback e.toLRSHom.toShHom ≅
      derivedPullback g.toLRSHom.toShHom ⋙ derivedPullback r.toLRSHom.toShHom :=
  factorSquareIso r.toLRSHom.toShHom g.toLRSHom.toShHom e.toLRSHom.toShHom ι.toLRSHom.toShHom
    (congrArg (fun m : V ⟶ Z ↦ m.toLRSHom.toShHom) h)

/-- The map `Hom(Lg^* K, Lg^* L) → Hom(Le^* Lι^* K, Le^* Lι^* L)` of a commutative square of schemes
`r ≫ g = e ≫ ι`. -/
def schemeFactorSquareHom (r : V ⟶ W) (g : W ⟶ Z) (e : V ⟶ Y) (ι : Y ⟶ Z) (h : r ≫ g = e ≫ ι)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)))
    (φ : (derivedPullback g.toLRSHom.toShHom).obj K ⟶
      (derivedPullback g.toLRSHom.toShHom).obj L) :
    (derivedPullback e.toLRSHom.toShHom).obj ((derivedPullback ι.toLRSHom.toShHom).obj K) ⟶
      (derivedPullback e.toLRSHom.toShHom).obj ((derivedPullback ι.toLRSHom.toShHom).obj L) :=
  factorSquareHom r.toLRSHom.toShHom g.toLRSHom.toShHom e.toLRSHom.toShHom ι.toLRSHom.toShHom
    (congrArg (fun m : V ⟶ Z ↦ m.toLRSHom.toShHom) h) K L φ

/-- The map `schemeFactorSquareHom` is `Lr^*` followed by conjugation with `schemeFactorSquareIso`.
-/
theorem schemeFactorSquareHom_eq (r : V ⟶ W) (g : W ⟶ Z) (e : V ⟶ Y) (ι : Y ⟶ Z)
    (h : r ≫ g = e ≫ ι)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)))
    (φ : (derivedPullback g.toLRSHom.toShHom).obj K ⟶
      (derivedPullback g.toLRSHom.toShHom).obj L) :
    schemeFactorSquareHom r g e ι h K L φ =
      (schemeFactorSquareIso r g e ι h).hom.app K ≫
        (derivedPullback r.toLRSHom.toShHom).map φ ≫ (schemeFactorSquareIso r g e ι h).inv.app L :=
  factorSquareHom_eq r.toLRSHom.toShHom g.toLRSHom.toShHom e.toLRSHom.toShHom ι.toLRSHom.toShHom
    (congrArg (fun m : V ⟶ Z ↦ m.toLRSHom.toShHom) h) K L φ

/-- The maps `schemeFactorHom` and `schemeFactorSquareHom` commute for two squares `r ≫ g = e ≫ ι`
and `r' ≫ g' = e' ≫ ι` with `s ≫ e = e'`, `t ≫ g = g'` and `s ≫ r = r' ≫ t`. -/
theorem schemeFactorHom_schemeFactorSquareHom (r : V ⟶ W) (g : W ⟶ Z) (e : V ⟶ Y) (ι : Y ⟶ Z)
    (s : V' ⟶ V) (t : W' ⟶ W) (r' : V' ⟶ W') (g' : W' ⟶ Z) (e' : V' ⟶ Y) (h : r ≫ g = e ≫ ι)
    (h' : r' ≫ g' = e' ≫ ι) (hse : s ≫ e = e') (ht : t ≫ g = g') (hsr : s ≫ r = r' ≫ t)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)))
    (φ : (derivedPullback g.toLRSHom.toShHom).obj K ⟶
      (derivedPullback g.toLRSHom.toShHom).obj L) :
    schemeFactorHom s e e' hse ((derivedPullback ι.toLRSHom.toShHom).obj K)
        ((derivedPullback ι.toLRSHom.toShHom).obj L) (schemeFactorSquareHom r g e ι h K L φ) =
      schemeFactorSquareHom r' g' e' ι h' K L (schemeFactorHom t g g' ht K L φ) :=
  factorHom_factorSquareHom r.toLRSHom.toShHom g.toLRSHom.toShHom e.toLRSHom.toShHom
    ι.toLRSHom.toShHom s.toLRSHom.toShHom t.toLRSHom.toShHom r'.toLRSHom.toShHom
    g'.toLRSHom.toShHom e'.toLRSHom.toShHom (congrArg (fun m : V ⟶ Z ↦ m.toLRSHom.toShHom) h)
    (congrArg (fun m : V' ⟶ Z ↦ m.toLRSHom.toShHom) h')
    (congrArg (fun m : V' ⟶ Y ↦ m.toLRSHom.toShHom) hse)
    (congrArg (fun m : W' ⟶ Z ↦ m.toLRSHom.toShHom) ht)
    (congrArg (fun m : V' ⟶ W ↦ m.toLRSHom.toShHom) hsr) K L φ

end SquareSchemes

end DCAG.DerivedPullback

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{v, u} I)

/-! ### Factorizations of the transition and projection morphisms -/

/-- The transition morphism `X_j ⟶ X_i` is a morphism over `X₀`. -/
theorem transition_comp_toFixedStage {i j : D.LaterIndex} (h : i.1 ≤ j.1) :
    D.transition h ≫ D.toFixedStage i = D.toFixedStage j :=
  pullback.lift_fst _ _ _

/-- The projection `X ⟶ X_i` is a morphism over `X₀`. -/
theorem projection_comp_toFixedStage (i : D.LaterIndex) :
    D.projection i ≫ D.toFixedStage i = D.limitToFixedStage :=
  pullback.lift_fst _ _ _

/-- The transition morphism `X_i ⟶ X_i` is the identity. -/
theorem transition_refl (i : D.LaterIndex) :
    D.transition (le_refl i.1) = 𝟙 (D.schemeAt i) := by
  apply pullback.hom_ext <;> simp [transition]

/-- The transition morphisms compose. -/
theorem transition_comp_transition {i j k : D.LaterIndex} (hij : i.1 ≤ j.1) (hjk : j.1 ≤ k.1) :
    D.transition hjk ≫ D.transition hij = D.transition (hij.trans hjk) := by
  apply pullback.hom_ext
  · simp only [transition, Category.assoc, pullback.lift_fst]
  · simp only [transition, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
      ← Functor.map_comp]
    exact congrArg (fun m ↦ pullback.snd D.X₀.hom (D.baseMap k) ≫ D.descent.system.map m)
      (Subsingleton.elim _ _)

/-- The projections from `X` commute with the transition morphisms. -/
theorem projection_comp_transition {i j : D.LaterIndex} (h : i.1 ≤ j.1) :
    D.projection j ≫ D.transition h = D.projection i := by
  apply pullback.hom_ext
  · simp only [transition, projection, Category.assoc, pullback.lift_fst]
  · simp only [transition, projection, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    exact congrArg (fun m ↦ pullback.snd D.X₀.hom (D.descent.limitCone.π.app (op D.descent.base))
      ≫ m) (D.descent.limitCone.w (homOfLE h).op)

/-- There is an index `i ≥ 0`. -/
theorem nonempty_laterIndex : Nonempty D.LaterIndex :=
  ⟨⟨D.descent.base, le_refl _⟩⟩

/-- The indices `i ≥ 0` are directed. -/
theorem isDirected_laterIndex : IsDirected D.LaterIndex (· ≤ ·) := by
  constructor
  intro i j
  obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i.1 j.1
  exact ⟨⟨k, i.2.trans hik⟩, hik, hjk⟩

/-! ### The system of derived morphism sets -/

variable (K₀ L₀ : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace)))

/-- The map `Hom(K_i, L_i) → Hom(K_j, L_j)` for `i ≤ j`. -/
def homTransition {i j : D.LaterIndex} (h : i.1 ≤ j.1)
    (φ : (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj K₀ ⟶
      (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj L₀) :
    (derivedPullback (D.toFixedStage j).toLRSHom.toShHom).obj K₀ ⟶
      (derivedPullback (D.toFixedStage j).toLRSHom.toShHom).obj L₀ :=
  DCAG.DerivedPullback.schemeFactorHom (D.transition h) (D.toFixedStage i) (D.toFixedStage j)
    (D.transition_comp_toFixedStage h) K₀ L₀ φ

/-- The map `Hom(K_i, L_i) → Hom(K, L)`. -/
def homComparison (i : D.LaterIndex)
    (φ : (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj K₀ ⟶
      (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj L₀) :
    (derivedPullback D.limitToFixedStage.toLRSHom.toShHom).obj K₀ ⟶
      (derivedPullback D.limitToFixedStage.toLRSHom.toShHom).obj L₀ :=
  DCAG.DerivedPullback.schemeFactorHom (D.projection i) (D.toFixedStage i) D.limitToFixedStage
    (D.projection_comp_toFixedStage i) K₀ L₀ φ

/-- The map `Hom(K_i, L_i) → Hom(K_i, L_i)` is the identity. -/
theorem homTransition_refl (i : D.LaterIndex) :
    D.homTransition K₀ L₀ (le_refl i.1) = id :=
  funext fun φ ↦ DCAG.DerivedPullback.schemeFactorHom_id (D.transition_refl i)
    (D.toFixedStage i) (D.transition_comp_toFixedStage (le_refl i.1)) K₀ L₀ φ

/-- The maps `Hom(K_i, L_i) → Hom(K_j, L_j)` compose. -/
theorem homTransition_homTransition {i j k : D.LaterIndex} (hij : i.1 ≤ j.1) (hjk : j.1 ≤ k.1)
    (φ : (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj K₀ ⟶
      (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj L₀) :
    D.homTransition K₀ L₀ hjk (D.homTransition K₀ L₀ hij φ) =
      D.homTransition K₀ L₀ (hij.trans hjk) φ :=
  DCAG.DerivedPullback.schemeFactorHom_comp (D.transition hjk) (D.transition hij)
    (D.toFixedStage i) (D.toFixedStage j) (D.transition (hij.trans hjk)) (D.toFixedStage k)
    (D.transition_comp_toFixedStage hij) (D.transition_comp_transition hij hjk)
    (D.transition_comp_toFixedStage (hij.trans hjk)) (D.transition_comp_toFixedStage hjk)
    K₀ L₀ φ

/-- The maps `Hom(K_i, L_i) → Hom(K, L)` commute with the maps of the system. -/
theorem homComparison_homTransition {i j : D.LaterIndex} (h : i.1 ≤ j.1)
    (φ : (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj K₀ ⟶
      (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj L₀) :
    D.homComparison K₀ L₀ j (D.homTransition K₀ L₀ h φ) = D.homComparison K₀ L₀ i φ :=
  DCAG.DerivedPullback.schemeFactorHom_comp (D.projection j) (D.transition h)
    (D.toFixedStage i) (D.toFixedStage j) (D.projection i) D.limitToFixedStage
    (D.transition_comp_toFixedStage h) (D.projection_comp_transition h)
    (D.projection_comp_toFixedStage i) (D.projection_comp_toFixedStage j) K₀ L₀ φ

/-- The map `colim Hom(K_i, L_i) → Hom(K, L)` is bijective: every morphism `K ⟶ L` comes from some
`Hom(K_i, L_i)`, and two morphisms `K_i ⟶ L_i` with the same image agree in some `Hom(K_j, L_j)`. -/
def HomDescent : Prop :=
  (∀ ψ : (derivedPullback D.limitToFixedStage.toLRSHom.toShHom).obj K₀ ⟶
        (derivedPullback D.limitToFixedStage.toLRSHom.toShHom).obj L₀,
      ∃ (i : D.LaterIndex)
        (φ : (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj K₀ ⟶
          (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj L₀),
        D.homComparison K₀ L₀ i φ = ψ) ∧
    ∀ (i : D.LaterIndex)
      (φ φ' : (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj K₀ ⟶
        (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj L₀),
      D.homComparison K₀ L₀ i φ = D.homComparison K₀ L₀ i φ' →
        ∃ (j : D.LaterIndex) (h : i.1 ≤ j.1),
          D.homTransition K₀ L₀ h φ = D.homTransition K₀ L₀ h φ'

/-! ### The system of derived morphism sets as a functor -/

/-- The system `i ↦ Hom(K_i, L_i)` as a functor. -/
def homFunctor : D.LaterIndex ⥤ Type (u + 1) where
  obj i := (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj K₀ ⟶
    (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj L₀
  map h := TypeCat.ofHom (D.homTransition K₀ L₀ (leOfHom h))
  map_id i := by
    ext φ
    exact congrFun (D.homTransition_refl K₀ L₀ i) φ
  map_comp f g := by
    ext φ
    exact (D.homTransition_homTransition K₀ L₀ (leOfHom f) (leOfHom g) φ).symm

/-- The cocone with vertex `Hom(K, L)` on the system `i ↦ Hom(K_i, L_i)`. -/
def homCocone : Cocone (D.homFunctor K₀ L₀) where
  pt := (derivedPullback D.limitToFixedStage.toLRSHom.toShHom).obj K₀ ⟶
    (derivedPullback D.limitToFixedStage.toLRSHom.toShHom).obj L₀
  ι :=
    { app i := TypeCat.ofHom (D.homComparison K₀ L₀ i)
      naturality := fun i j h ↦ by
        ext φ
        exact D.homComparison_homTransition K₀ L₀ (leOfHom h) φ }

/-! ### Restriction to a quasi-compact open of the fixed stage -/

/-- The relative descent situation of a quasi-compact open `U₀` of `X₀`, over the same system
`(S_i)`. -/
def restrict (U₀ : D.X₀.left.Opens) (hU₀ : IsCompact (U₀ : Set D.X₀.left)) :
    RelativeDescentSituation.{v, u} I where
  descent := D.descent
  X₀ := Over.mk (U₀.ι ≫ D.X₀.hom)
  flat := by
    have := D.flat
    exact (inferInstance : Flat (U₀.ι ≫ D.X₀.hom))
  finitePresentation := by
    have := D.finitePresentation.locallyOfFinitePresentation
    have := D.finitePresentation.quasiSeparated
    have : QuasiSeparatedSpace (D.descent.system.obj (op D.descent.base)) :=
      D.descent.quasiSeparated D.descent.base
    have : CompactSpace U₀.toScheme := isCompact_iff_compactSpace.mp hU₀
    exact ⟨(inferInstance : LocallyOfFinitePresentation (U₀.ι ≫ D.X₀.hom)),
      (inferInstance : QuasiCompact (U₀.ι ≫ D.X₀.hom)),
      (inferInstance : QuasiSeparated (U₀.ι ≫ D.X₀.hom))⟩

attribute [local implicit_reducible] restrict

variable (U₀ : D.X₀.left.Opens) (hU₀ : IsCompact (U₀ : Set D.X₀.left))

/-- The morphism `U_i = S_i ×_{S₀} U₀ ⟶ X_i`. -/
def restrictToAmbient (i : D.LaterIndex) :
    (D.restrict U₀ hU₀).schemeAt i ⟶ D.schemeAt i :=
  (pullbackRightPullbackFstIso D.X₀.hom (D.baseMap i) U₀.ι).inv ≫
    pullback.snd U₀.ι (D.toFixedStage i)

/-- The morphism `U_i ⟶ X_i` is an open immersion. -/
instance isOpenImmersion_restrictToAmbient (i : D.LaterIndex) :
    IsOpenImmersion (D.restrictToAmbient U₀ hU₀ i) :=
  inferInstanceAs (IsOpenImmersion ((pullbackRightPullbackFstIso D.X₀.hom (D.baseMap i) U₀.ι).inv ≫
    pullback.snd U₀.ι (D.toFixedStage i)))

/-- The morphism `U_i ⟶ X_i` lies over `U₀ ⟶ X₀`. -/
theorem restrictToAmbient_comp_toFixedStage (i : D.LaterIndex) :
    D.restrictToAmbient U₀ hU₀ i ≫ D.toFixedStage i =
      (D.restrict U₀ hU₀).toFixedStage i ≫ U₀.ι :=
  (Category.assoc _ _ _).trans
    (pullbackRightPullbackFstIso_inv_snd_fst D.X₀.hom (D.baseMap i) U₀.ι)

/-- The morphism `U_i ⟶ X_i` is a morphism over `S_i`. -/
theorem restrictToAmbient_comp_snd (i : D.LaterIndex) :
    D.restrictToAmbient U₀ hU₀ i ≫ pullback.snd D.X₀.hom (D.baseMap i) =
      pullback.snd (U₀.ι ≫ D.X₀.hom) (D.baseMap i) :=
  (Category.assoc _ _ _).trans
    (pullbackRightPullbackFstIso_inv_snd_snd D.X₀.hom (D.baseMap i) U₀.ι)

/-- The base change of the inclusion of an open `U` of `X` along `X ×_S Y ⟶ X` has the preimage of
`U` as its range. -/
private theorem opensRange_pullbackRightPullbackFstIso_inv_comp_snd {S X Y : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (U : X.Opens) :
    ((pullbackRightPullbackFstIso f g U.ι).inv ≫ pullback.snd U.ι (pullback.fst f g)).opensRange =
      pullback.fst f g ⁻¹ᵁ U := by
  have h := Scheme.Hom.opensRange_comp_of_isIso (pullbackRightPullbackFstIso f g U.ι).inv
    (pullback.snd U.ι (pullback.fst f g))
  rwa [Scheme.Hom.opensRange_pullbackSnd, Scheme.Opens.opensRange_ι] at h

/-- The range of `U_i ⟶ X_i` is the preimage of `U₀`. -/
theorem opensRange_restrictToAmbient (i : D.LaterIndex) :
    (D.restrictToAmbient U₀ hU₀ i).opensRange = D.toFixedStage i ⁻¹ᵁ U₀ :=
  opensRange_pullbackRightPullbackFstIso_inv_comp_snd D.X₀.hom (D.baseMap i) U₀

/-- The morphism `U = S ×_{S₀} U₀ ⟶ X`. -/
def restrictToAmbientLimit : (D.restrict U₀ hU₀).limitScheme ⟶ D.limitScheme :=
  (pullbackRightPullbackFstIso D.X₀.hom (D.descent.limitCone.π.app (op D.descent.base)) U₀.ι).inv ≫
    pullback.snd U₀.ι D.limitToFixedStage

/-- The morphism `U ⟶ X` is an open immersion. -/
instance isOpenImmersion_restrictToAmbientLimit :
    IsOpenImmersion (D.restrictToAmbientLimit U₀ hU₀) :=
  inferInstanceAs (IsOpenImmersion ((pullbackRightPullbackFstIso D.X₀.hom
      (D.descent.limitCone.π.app (op D.descent.base)) U₀.ι).inv ≫
    pullback.snd U₀.ι D.limitToFixedStage))

/-- The morphism `U ⟶ X` lies over `U₀ ⟶ X₀`. -/
theorem restrictToAmbientLimit_comp_limitToFixedStage :
    D.restrictToAmbientLimit U₀ hU₀ ≫ D.limitToFixedStage =
      (D.restrict U₀ hU₀).limitToFixedStage ≫ U₀.ι :=
  (Category.assoc _ _ _).trans (pullbackRightPullbackFstIso_inv_snd_fst D.X₀.hom
    (D.descent.limitCone.π.app (op D.descent.base)) U₀.ι)

/-- The morphism `U ⟶ X` is a morphism over `S`. -/
theorem restrictToAmbientLimit_comp_snd :
    D.restrictToAmbientLimit U₀ hU₀ ≫
        pullback.snd D.X₀.hom (D.descent.limitCone.π.app (op D.descent.base)) =
      pullback.snd (U₀.ι ≫ D.X₀.hom) (D.descent.limitCone.π.app (op D.descent.base)) :=
  (Category.assoc _ _ _).trans (pullbackRightPullbackFstIso_inv_snd_snd D.X₀.hom
    (D.descent.limitCone.π.app (op D.descent.base)) U₀.ι)

/-- The range of `U ⟶ X` is the preimage of `U₀`. -/
theorem opensRange_restrictToAmbientLimit :
    (D.restrictToAmbientLimit U₀ hU₀).opensRange = D.limitToFixedStage ⁻¹ᵁ U₀ :=
  opensRange_pullbackRightPullbackFstIso_inv_comp_snd D.X₀.hom
    (D.descent.limitCone.π.app (op D.descent.base)) U₀

/-- The morphisms `U_i ⟶ X_i` commute with the transition morphisms. -/
theorem restrictToAmbient_transition {i j : D.LaterIndex} (h : i.1 ≤ j.1) :
    (D.restrict U₀ hU₀).transition h ≫ D.restrictToAmbient U₀ hU₀ i =
      D.restrictToAmbient U₀ hU₀ j ≫ D.transition h := by
  apply pullback.hom_ext
  · rw [Category.assoc, D.restrictToAmbient_comp_toFixedStage U₀ hU₀ i, ← Category.assoc,
      (D.restrict U₀ hU₀).transition_comp_toFixedStage h, Category.assoc,
      D.transition_comp_toFixedStage h, D.restrictToAmbient_comp_toFixedStage U₀ hU₀ j]
  · rw [Category.assoc, D.restrictToAmbient_comp_snd U₀ hU₀ i, Category.assoc,
      show D.transition h ≫ pullback.snd D.X₀.hom (D.baseMap i) =
          pullback.snd D.X₀.hom (D.baseMap j) ≫ D.descent.system.map (homOfLE h).op from
        pullback.lift_snd _ _ _,
      ← Category.assoc, D.restrictToAmbient_comp_snd U₀ hU₀ j]
    exact pullback.lift_snd _ _ _

/-- The morphisms `U_i ⟶ X_i` and `U ⟶ X` commute with the projections. -/
theorem restrictToAmbient_projection (i : D.LaterIndex) :
    (D.restrict U₀ hU₀).projection i ≫ D.restrictToAmbient U₀ hU₀ i =
      D.restrictToAmbientLimit U₀ hU₀ ≫ D.projection i := by
  apply pullback.hom_ext
  · rw [Category.assoc, D.restrictToAmbient_comp_toFixedStage U₀ hU₀ i, ← Category.assoc,
      (D.restrict U₀ hU₀).projection_comp_toFixedStage i, Category.assoc,
      D.projection_comp_toFixedStage i,
      D.restrictToAmbientLimit_comp_limitToFixedStage U₀ hU₀]
  · rw [Category.assoc, D.restrictToAmbient_comp_snd U₀ hU₀ i, Category.assoc,
      show D.projection i ≫ pullback.snd D.X₀.hom (D.baseMap i) =
          pullback.snd D.X₀.hom (D.descent.limitCone.π.app (op D.descent.base)) ≫
            D.descent.limitCone.π.app (op i.1) from pullback.lift_snd _ _ _,
      ← Category.assoc, D.restrictToAmbientLimit_comp_snd U₀ hU₀]
    exact pullback.lift_snd _ _ _

/-! ### Base change of the derived pullbacks of the restricted situation -/

/-- The restriction `Hom(K_i, L_i) → Hom(K_i|_{U_i}, L_i|_{U_i})`. -/
def homRestrictToOpen (i : D.LaterIndex)
    (φ : (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj K₀ ⟶
      (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj L₀) :
    (derivedPullback ((D.restrict U₀ hU₀).toFixedStage i).toLRSHom.toShHom).obj
        ((derivedPullback U₀.ι.toLRSHom.toShHom).obj K₀) ⟶
      (derivedPullback ((D.restrict U₀ hU₀).toFixedStage i).toLRSHom.toShHom).obj
        ((derivedPullback U₀.ι.toLRSHom.toShHom).obj L₀) :=
  DCAG.DerivedPullback.schemeFactorSquareHom (D.restrictToAmbient U₀ hU₀ i) (D.toFixedStage i)
    ((D.restrict U₀ hU₀).toFixedStage i) U₀.ι (D.restrictToAmbient_comp_toFixedStage U₀ hU₀ i)
    K₀ L₀ φ

/-- The restriction `Hom(K, L) → Hom(K|_U, L|_U)`. -/
def homRestrictToOpenLimit
    (φ : (derivedPullback D.limitToFixedStage.toLRSHom.toShHom).obj K₀ ⟶
      (derivedPullback D.limitToFixedStage.toLRSHom.toShHom).obj L₀) :
    (derivedPullback (D.restrict U₀ hU₀).limitToFixedStage.toLRSHom.toShHom).obj
        ((derivedPullback U₀.ι.toLRSHom.toShHom).obj K₀) ⟶
      (derivedPullback (D.restrict U₀ hU₀).limitToFixedStage.toLRSHom.toShHom).obj
        ((derivedPullback U₀.ι.toLRSHom.toShHom).obj L₀) :=
  DCAG.DerivedPullback.schemeFactorSquareHom (D.restrictToAmbientLimit U₀ hU₀)
    D.limitToFixedStage (D.restrict U₀ hU₀).limitToFixedStage U₀.ι
    (D.restrictToAmbientLimit_comp_limitToFixedStage U₀ hU₀) K₀ L₀ φ

/-- The restriction to `U₀` commutes with the maps of the systems. -/
theorem homTransition_homRestrictToOpen {i j : D.LaterIndex} (h : i.1 ≤ j.1)
    (φ : (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj K₀ ⟶
      (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj L₀) :
    (D.restrict U₀ hU₀).homTransition ((derivedPullback U₀.ι.toLRSHom.toShHom).obj K₀)
        ((derivedPullback U₀.ι.toLRSHom.toShHom).obj L₀) h
        (D.homRestrictToOpen K₀ L₀ U₀ hU₀ i φ) =
      D.homRestrictToOpen K₀ L₀ U₀ hU₀ j (D.homTransition K₀ L₀ h φ) :=
  DCAG.DerivedPullback.schemeFactorHom_schemeFactorSquareHom (D.restrictToAmbient U₀ hU₀ i)
    (D.toFixedStage i) ((D.restrict U₀ hU₀).toFixedStage i) U₀.ι
    ((D.restrict U₀ hU₀).transition h) (D.transition h) (D.restrictToAmbient U₀ hU₀ j)
    (D.toFixedStage j) ((D.restrict U₀ hU₀).toFixedStage j)
    (D.restrictToAmbient_comp_toFixedStage U₀ hU₀ i)
    (D.restrictToAmbient_comp_toFixedStage U₀ hU₀ j)
    ((D.restrict U₀ hU₀).transition_comp_toFixedStage h) (D.transition_comp_toFixedStage h)
    (D.restrictToAmbient_transition U₀ hU₀ h) K₀ L₀ φ

/-- The restriction to `U₀` commutes with the maps to `Hom(K, L)` and `Hom(K|_U, L|_U)`. -/
theorem homComparison_homRestrictToOpen (i : D.LaterIndex)
    (φ : (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj K₀ ⟶
      (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj L₀) :
    (D.restrict U₀ hU₀).homComparison ((derivedPullback U₀.ι.toLRSHom.toShHom).obj K₀)
        ((derivedPullback U₀.ι.toLRSHom.toShHom).obj L₀) i
        (D.homRestrictToOpen K₀ L₀ U₀ hU₀ i φ) =
      D.homRestrictToOpenLimit K₀ L₀ U₀ hU₀ (D.homComparison K₀ L₀ i φ) :=
  DCAG.DerivedPullback.schemeFactorHom_schemeFactorSquareHom (D.restrictToAmbient U₀ hU₀ i)
    (D.toFixedStage i) ((D.restrict U₀ hU₀).toFixedStage i) U₀.ι
    ((D.restrict U₀ hU₀).projection i) (D.projection i) (D.restrictToAmbientLimit U₀ hU₀)
    D.limitToFixedStage (D.restrict U₀ hU₀).limitToFixedStage
    (D.restrictToAmbient_comp_toFixedStage U₀ hU₀ i)
    (D.restrictToAmbientLimit_comp_limitToFixedStage U₀ hU₀)
    ((D.restrict U₀ hU₀).projection_comp_toFixedStage i) (D.projection_comp_toFixedStage i)
    (D.restrictToAmbient_projection U₀ hU₀ i) K₀ L₀ φ

/-- The property `HomDescent` for the restrictions of `K₀` and `L₀` to a quasi-compact open `U₀` of
`X₀`. -/
def RestrictHomDescent : Prop :=
  (D.restrict U₀ hU₀).HomDescent ((derivedPullback U₀.ι.toLRSHom.toShHom).obj K₀)
    ((derivedPullback U₀.ι.toLRSHom.toShHom).obj L₀)

end AlgebraicGeometry.RelativeDescentSituation

end
