/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineDifferentialsIso/Vanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineDifferentials.Basic

/-!
# Derivations relative to a morphism of schemes

Let `f : X ⟶ S` be a morphism of schemes and `M` a sheaf of `𝒪_X`-modules. A derivation of `𝒪_X`
with values in `M` that vanishes on the image of `𝒪_S ⟶ f_* 𝒪_X` vanishes on the image of `f⁻¹𝒪_S ⟶
𝒪_X`.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.constants`: the presheaf of rings of the sections
  on which a derivation vanishes.
* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.constantsSheaf`: the same as a sheaf of rings on a
  scheme.
* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.toStructuralDerivation`: a derivation relative to
  `𝒪_S ⟶ f_* 𝒪_X` as a derivation relative to `f⁻¹𝒪_S ⟶ 𝒪_X`.

## Main results

* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.constants_isSheaf`: for values in a sheaf of
  modules, the sections on which a derivation vanishes form a sheaf.
* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.d_inverseImageStructureMap_eq_zero`: the vanishing
  on the image of `f⁻¹𝒪_S`.

## References

* [Stacks Project, Tag 01UO](https://stacks.math.columbia.edu/tag/01UO)
* [Stacks Project, Tag 08RM](https://stacks.math.columbia.edu/tag/08RM)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u v w w' u₁ u₂

namespace DCAG.AlgebraicGeometry.AffineDifferentialsIso

/-! ### The sheaf of constants of a derivation -/

section Constants

variable {C₁ : Type u₁} [Category.{w} C₁] {C₂ : Type u₂} [Category.{w'} C₂] {F : C₁ ⥤ C₂}
  {O₁ : C₁ᵒᵖ ⥤ CommRingCat.{v}} {O₂ : C₂ᵒᵖ ⥤ CommRingCat.{v}} {φ : O₁ ⟶ F.op ⋙ O₂}
  {M : PresheafOfModules.{v} (O₂ ⋙ forget₂ CommRingCat.{v} RingCat.{v})}
  (D : PresheafOfModulesOfCommRing.Derivation M φ)

/-- The subring of the sections on which a derivation vanishes. -/
def constantsSubring (U : C₂ᵒᵖ) : Subring (O₂.obj U) where
  carrier := {a | D.d a = 0}
  mul_mem' {a b} ha hb := by
    have h := D.d_mul a b
    rwa [show D.d a = 0 from ha, show D.d b = 0 from hb, smul_zero, smul_zero, add_zero] at h
  one_mem' := D.d_one U
  add_mem' {a b} ha hb := by
    have h := map_add D.d a b
    rwa [show D.d a = 0 from ha, show D.d b = 0 from hb, add_zero] at h
  zero_mem' := map_zero D.d
  neg_mem' {a} ha := by
    have h := map_neg D.d a
    rwa [show D.d a = 0 from ha, neg_zero] at h

/-- The presheaf of commutative rings of the sections on which a derivation vanishes. -/
@[simps obj]
def constants : C₂ᵒᵖ ⥤ CommRingCat.{v} where
  obj U := CommRingCat.of (constantsSubring D U)
  map {U V} i := CommRingCat.ofHom
    { toFun a := ⟨(O₂.map i) a.1, by
        have h := D.d_map i a.1
        rwa [show D.d a.1 = 0 from a.2, map_zero] at h⟩
      map_one' := Subtype.ext (by simp)
      map_mul' a b := Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' a b := Subtype.ext (by simp) }
  map_id U := by
    apply CommRingCat.hom_ext
    ext a
    exact congrArg (fun g => (ConcreteCategory.hom g) a.1) (O₂.map_id U)
  map_comp {U V W} i j := by
    apply CommRingCat.hom_ext
    ext a
    exact congrArg (fun g => (ConcreteCategory.hom g) a.1) (O₂.map_comp i j)

/-- The inclusion of the presheaf of sections on which a derivation vanishes. -/
@[simps]
def constantsι : constants D ⟶ O₂ where
  app U := CommRingCat.ofHom (constantsSubring D U).subtype
  naturality _ _ _ := rfl

end Constants

/-! ### The constants form a sheaf -/

section Sheaf

variable {Z : TopCat.{u}} {C₁ : Type u₁} [Category.{w} C₁] {F : C₁ ⥤ Opens Z}
  {O₁ : C₁ᵒᵖ ⥤ CommRingCat.{u}} {O₂ : (Opens Z)ᵒᵖ ⥤ CommRingCat.{u}}
  {φ : O₁ ⟶ F.op ⋙ O₂}
  {M : PresheafOfModules.{u} (O₂ ⋙ forget₂ CommRingCat.{u} RingCat.{u})}
  (hO : TopCat.Presheaf.IsSheaf O₂) (hM : TopCat.Presheaf.IsSheaf M.presheaf)
  (D : PresheafOfModulesOfCommRing.Derivation M φ)

include hO hM in
/-- The sections on which a derivation with values in a sheaf of modules vanishes form a sheaf of
rings. -/
theorem constants_isSheaf : TopCat.Presheaf.IsSheaf (constants D) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι W sf hsf
  have hsf' : TopCat.Presheaf.IsCompatible O₂ W (fun i => (sf i).1) := fun i j =>
    congrArg Subtype.val (hsf i j)
  obtain ⟨s, hs, huniq⟩ := hO.isSheafUniqueGluing W (fun i => (sf i).1) hsf'
  have hD : D.d s = 0 := by
    refine TopCat.Presheaf.IsSheaf.section_ext hM ?_
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    refine ⟨W i, le_iSup W i, hi, ?_⟩
    have h1 := D.d_map (homOfLE (le_iSup W i)).op s
    have h2 : (O₂.map (homOfLE (le_iSup W i)).op) s = (sf i).1 := hs i
    refine Eq.trans ?_ (map_zero _).symm
    exact h1.symm.trans ((congrArg D.d h2).trans (sf i).2)
  exact ⟨⟨s, hD⟩, fun i => Subtype.ext (hs i),
    fun t ht => Subtype.ext (huniq t.1 fun i => congrArg Subtype.val (ht i))⟩

end Sheaf

/-! ### The converse of `comorphismDerivation` -/

section Crux

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules)
  (D : PresheafOfModulesOfCommRing.Derivation M.val f.c)

/- A subsheaf of rings of `𝒪_X`, cut out inside the structure sheaf by `D`: the input is
exactly `f`, `M` and `D`.  The library's other sheaves of commutative rings of this form pair a
presheaf built from quite different data — the stalks at the generic points, a quasi-regular
presentation, an equalizer of two algebra morphisms, a square-zero extension by a module, a
concrete subalgebra, a sheafified topological pullback — with its own sheaf condition. -/

/-- The sheaf of rings of the sections of `𝒪_X` on which a derivation relative to `𝒪_S ⟶ f_* 𝒪_X`
vanishes. -/
def constantsSheaf : TopCat.Sheaf CommRingCat.{u} X :=
  ⟨constants D, constants_isSheaf X.sheaf.property M.isSheaf D⟩

/-- The inclusion of `constantsSheaf` in the structure sheaf. -/
def constantsSheafι : constantsSheaf f M D ⟶ X.sheaf := ObjectProperty.homMk (constantsι D)

/-- The factorization of `𝒪_S ⟶ f_* 𝒪_X` through the direct image of `constantsSheaf`. -/
def comorphismToConstants : S.sheaf ⟶
    (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj (constantsSheaf f M D) :=
  ObjectProperty.homMk
    { app V := CommRingCat.ofHom
        { toFun b := ⟨(f.c.app V).hom b, D.d_app b⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' a b := Subtype.ext (map_mul _ a b)
          map_zero' := Subtype.ext (map_zero _)
          map_add' a b := Subtype.ext (map_add _ a b) }
      naturality V W i := by
        apply CommRingCat.hom_ext
        ext b
        exact Subtype.ext
          (congrArg (fun g => (ConcreteCategory.hom g) b) (f.c.naturality i)) }

/-- The morphism `comorphismToConstants` followed by the inclusion is `𝒪_S ⟶ f_* 𝒪_X`. -/
theorem comorphismToConstants_comp :
    comorphismToConstants f M D ≫ (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).map
      (constantsSheafι f M D) = (⟨f.c⟩ :
        S.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj X.sheaf) :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => rfl))

/-- A derivation of `𝒪_X` relative to `𝒪_S ⟶ f_* 𝒪_X`, with values in a sheaf of modules, vanishes
on the image of `f⁻¹𝒪_S ⟶ 𝒪_X`. -/
theorem d_inverseImageStructureMap_eq_zero (W : (Opens X)ᵒᵖ)
    (a : ((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf).presheaf.obj W) :
    D.d (((inverseImageStructureMap f).hom.app W).hom a) = 0 := by
  have key : ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base).homEquiv
          S.sheaf (constantsSheaf f M D)).symm (comorphismToConstants f M D) ≫
        constantsSheafι f M D = inverseImageStructureMap f := by
    rw [inverseImageStructureMap, ← comorphismToConstants_comp f M D,
      Adjunction.homEquiv_naturality_right_symm]
  obtain ⟨σ, hσ⟩ : ∃ σ : (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf ⟶
      constantsSheaf f M D, σ ≫ constantsSheafι f M D = inverseImageStructureMap f := ⟨_, key⟩
  have h3 := congrArg
    (fun (g : (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf ⟶ X.sheaf) =>
      (g.hom.app W).hom a) hσ
  exact (congrArg D.d h3.symm).trans ((σ.hom.app W).hom a).2

/-- A derivation of `𝒪_X` relative to `𝒪_S ⟶ f_* 𝒪_X`, with values in a sheaf of modules, as a
derivation relative to `f⁻¹𝒪_S ⟶ 𝒪_X`. -/
def toStructuralDerivation : SheafOfModules.SheafDerivation (inverseImageStructureMap f) M where
  d := D.d
  d_mul := D.d_mul
  d_map := D.d_map
  d_app {W} a := d_inverseImageStructureMap_eq_zero f M D W a

end Crux

end DCAG.AlgebraicGeometry.AffineDifferentialsIso

end
