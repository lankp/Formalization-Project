/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Topologies/GlobalFunctionsAtlas.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvariantSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheaf
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf

/-!
# Global functions on an algebraic space

A global function on a presheaf `F` on the big fppf site of `S` is a compatible family of functions
on the schemes étale over `F`.  If `F` is an algebraic space, it extends uniquely to a compatible
family of functions on all schemes over `F`.  So global functions pull back along every morphism of
algebraic spaces.

## Main definitions

* `AlgebraicGeometry.Space.globalFunctions'`: the global functions on `F`.
* `AlgebraicGeometry.Space.chartFunctions`: the compatible families on all schemes over `F`.
* `AlgebraicGeometry.Space.globalFunctionsChartEquiv`: the isomorphism of the two rings for an
  algebraic space.
* `AlgebraicGeometry.Space.globalFunctionsMap`: the pullback of global functions.

## Main results

* `AlgebraicGeometry.Space.isSheaf_gammaBigFppfOver`: the functions on schemes form an fppf sheaf.
* `AlgebraicGeometry.Space.chartFunctionsToSmall_bijective`
* `AlgebraicGeometry.Space.globalFunctionsMap_id`, `AlgebraicGeometry.Space.globalFunctionsMap_comp`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0DF9
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The sheaf of functions on schemes -/

/-- The global functions of schemes form a sheaf on the big fppf site of `S`. -/
theorem isSheaf_gammaBigFppfOver :
    Presieve.IsSheaf (BigFppfOver.topology B S hS)
      ((BigFppfOver.toScheme B S hS).op ⋙ Scheme.Γ.{u} ⋙ forget CommRingCat) := by
  have h : Presheaf.IsSheaf B.topology
      (B.inclusion.op ⋙ Scheme.Γ.{u} ⋙ forget CommRingCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).2 (B.isSheaf_globalSections)
  rw [← isSheaf_iff_isSheaf_of_type]
  exact (Sheaf.over (⟨_, h⟩ : Sheaf B.topology (Type u)) (B.obj hS)).property

/-- The pullback of global functions along a morphism of the site. -/
private abbrev gammaMap {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : BigFppfOver B S hS} (f : Y ⟶ X) :
    Γ((BigFppfOver.toScheme B S hS).obj X, ⊤) →+* Γ((BigFppfOver.toScheme B S hS).obj Y, ⊤) :=
  (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map f).op).hom

private theorem gammaMap_comp {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y Z : BigFppfOver B S hS} (f : Z ⟶ Y) (g : Y ⟶ X)
    (s : Γ((BigFppfOver.toScheme B S hS).obj X, ⊤)) :
    gammaMap (f ≫ g) s = gammaMap f (gammaMap g s) :=
  congrArg (fun k ↦ k.hom s) (((BigFppfOver.toScheme B S hS).op ⋙ Scheme.Γ).map_comp g.op f.op)

/-- Global functions descend along a surjective étale morphism of schemes. -/
private theorem existsUnique_gammaMap_eq {X Y : BigFppfOver B S hS} (f : Y ⟶ X)
    (hs : Surjective ((BigFppfOver.toScheme B S hS).map f))
    (he : Etale ((BigFppfOver.toScheme B S hS).map f))
    (s : Γ((BigFppfOver.toScheme B S hS).obj Y, ⊤))
    (h : ∀ {Z : BigFppfOver B S hS} (g₁ g₂ : Z ⟶ Y), g₁ ≫ f = g₂ ≫ f →
      gammaMap g₁ s = gammaMap g₂ s) :
    ∃! t : Γ((BigFppfOver.toScheme B S hS).obj X, ⊤), gammaMap f t = s := by
  let P := (BigFppfOver.toScheme B S hS).op ⋙ Scheme.Γ.{u} ⋙ forget CommRingCat
  have hP : Presieve.IsSheafFor P (Presieve.singleton f) :=
    (Presieve.isSheafFor_iff_generate _).2 (isSheaf_gammaBigFppfOver B S hS _
      (sieve_generate_singleton_mem_topology_over B S hS f hs he))
  exact Presieve.isSheafFor_singleton.mp hP s fun g₁ g₂ ↦ h g₁ g₂

/-! ### Global functions and compatible families -/

variable (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The global functions on `F`: the global sections of the structure presheaf of its small étale
site. -/
abbrev globalFunctions' :=
  (structurePresheaf B S hS F ⋙ forget CommRingCat.{u}).sections

/-- The functions on the schemes over `F`, as a presheaf. -/
abbrev chartPresheaf : (CostructuredArrow yoneda F)ᵒᵖ ⥤ CommRingCat.{u} :=
  (CostructuredArrow.proj yoneda F ⋙ BigFppfOver.toScheme B S hS).op ⋙ Scheme.Γ.{u}

/-- The compatible families of functions on the schemes over `F`. -/
abbrev chartFunctions :=
  (chartPresheaf B S hS F ⋙ forget CommRingCat.{u}).sections

/-- The ring of compatible families of functions on the schemes over `F`. -/
instance chartFunctionsCommRing : CommRing (chartFunctions B S hS F) :=
  @Subring.toCommRing (∀ j, (chartPresheaf B S hS F).obj j) _
    (RingCat.sectionsSubring (chartPresheaf B S hS F ⋙ forget₂ CommRingCat RingCat))

/-- The ring of global functions on `F`. -/
noncomputable instance globalFunctionsCommRing' : CommRing (globalFunctions' B S hS F) :=
  @Subring.toCommRing (∀ j, (structurePresheaf B S hS F).obj j) _
    (RingCat.sectionsSubring
      (structurePresheaf B S hS F ⋙ forget₂ CommRingCat RingCat))

/-- The pullback of compatible families of functions along a morphism of presheaves. -/
def chartFunctionsMap {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : G ⟶ F) :
    chartFunctions B S hS F →+* chartFunctions B S hS G where
  toFun s := ⟨fun j ↦ s.val ((CostructuredArrow.map f).op.obj j),
    fun {j k} g ↦ s.property ((CostructuredArrow.map f).op.map g)⟩
  map_one' := by ext j; rfl
  map_mul' := by intro a b; ext j; rfl
  map_zero' := by ext j; rfl
  map_add' := by intro a b; ext j; rfl

/-- The restriction of a compatible family of functions to the schemes étale over `F`. -/
noncomputable def chartFunctionsToSmall :
    chartFunctions B S hS F →+* globalFunctions' B S hS F where
  toFun s := ⟨fun j ↦ s.val ((SmallEtale.inclusion B S hS F).op.obj j),
    fun {j k} g ↦ s.property ((SmallEtale.inclusion B S hS F).op.map g)⟩
  map_one' := by ext j; rfl
  map_mul' := by intro a b; ext j; rfl
  map_zero' := by ext j; rfl
  map_add' := by intro a b; ext j; rfl

variable {B S hS F} in
/-- The values of a global function on two schemes étale over `F` agree on every scheme over
both. -/
private theorem gammaMap_globalFunctions_eq (s : globalFunctions' B S hS F)
    (c c' : SmallEtale B S hS F) {Z : BigFppfOver B S hS} (k : Z ⟶ c.1.left) (k' : Z ⟶ c'.1.left)
    (h : yoneda.map k ≫ c.1.hom = yoneda.map k' ≫ c'.1.hom) :
    gammaMap k (s.val (op c)) = gammaMap k' (s.val (op c')) := by
  obtain ⟨R, β, r, hR⟩ := c.property.1 c'.1.hom
  have hr : yoneda.map (yoneda.preimage r) = r := yoneda.map_preimage r
  let T : SmallEtale B S hS F := ⟨CostructuredArrow.mk (yoneda.map β ≫ c'.1.hom),
    etale_comp_of_scheme B S hS β c'.1.hom (c.property.2 c'.1.hom r β hR) c'.property⟩
  let g : T ⟶ c := ObjectProperty.homMk
    (CostructuredArrow.homMk (yoneda.preimage r) (by rw [hr]; exact hR.w))
  let g' : T ⟶ c' := ObjectProperty.homMk (CostructuredArrow.homMk β rfl)
  have hg : gammaMap (yoneda.preimage r) (s.val (op c)) = gammaMap β (s.val (op c')) :=
    (s.property g.op).trans (s.property g'.op).symm
  obtain ⟨d, rfl, rfl⟩ : ∃ d : Z ⟶ R, d ≫ yoneda.preimage r = k ∧ d ≫ β = k' :=
    ⟨yoneda.preimage (hR.lift _ _ h), yoneda.map_injective (by simp),
      yoneda.map_injective (by simp)⟩
  exact (gammaMap_comp d _ _).trans ((congrArg (gammaMap d) hg).trans (gammaMap_comp d _ _).symm)

variable {B S hS F} in
/-- Let `q : A ⟶ F` be an étale atlas and `s` a function on `A` with one pullback along any two
morphisms to `A` over `F`.  For every scheme over `F`, there is one function on it that agrees with
`s` on every scheme over it and `A`. -/
private theorem existsUnique_extension {A : BigFppfOver B S hS} {q : yoneda.obj A ⟶ F}
    (hqs : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q)
    (hqe : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q)
    (s : Γ((BigFppfOver.toScheme B S hS).obj A, ⊤))
    (hs : ∀ ⦃Z : BigFppfOver B S hS⦄ (a a' : Z ⟶ A),
      yoneda.map a ≫ q = yoneda.map a' ≫ q → gammaMap a s = gammaMap a' s)
    (j : CostructuredArrow yoneda F) :
    ∃! t : Γ((BigFppfOver.toScheme B S hS).obj j.left, ⊤),
      ∀ ⦃Z : BigFppfOver B S hS⦄ (k : Z ⟶ j.left) (a : Z ⟶ A),
        yoneda.map a ≫ q = yoneda.map k ≫ j.hom → gammaMap k t = gammaMap a s := by
  obtain ⟨P, α, p, hp⟩ := hqe.1 j.hom
  have hp' : yoneda.map (yoneda.preimage p) = p := yoneda.map_preimage p
  obtain ⟨t, ht, htu⟩ := existsUnique_gammaMap_eq B S hS α (hqs.2 j.hom p α hp) (hqe.2 j.hom p α hp)
    (gammaMap (yoneda.preimage p) s) fun g₁ g₂ h ↦ by
      rw [← gammaMap_comp, ← gammaMap_comp]
      refine hs _ _ ?_
      rw [yoneda.map_comp, yoneda.map_comp, hp', Category.assoc, Category.assoc, hp.w,
        ← Category.assoc, ← Category.assoc, ← yoneda.map_comp, ← yoneda.map_comp, h]
  refine ⟨t, fun Z k a h ↦ ?_, fun t' ht' ↦ htu t' (ht' α _ (by rw [hp', hp.w]))⟩
  let d := yoneda.preimage (hp.lift _ _ h)
  have hd : d ≫ α = k := yoneda.map_injective (by simp [d])
  have hd' : d ≫ yoneda.preimage p = a := yoneda.map_injective (by simp [d])
  rw [← hd, ← hd', gammaMap_comp, gammaMap_comp, ht]

/-- If `F` is an algebraic space, a compatible family of functions on the schemes étale over `F`
extends uniquely to one on all schemes over `F`. -/
theorem chartFunctionsToSmall_bijective (hF : IsAlgebraicSpace B S hS F) :
    Function.Bijective (chartFunctionsToSmall B S hS F) := by
  obtain ⟨A, q, hqs, hqe⟩ := hF.exists_atlas
  constructor
  · intro s t hst
    have h (s : chartFunctions B S hS F) (j : CostructuredArrow yoneda F) ⦃Z : BigFppfOver B S hS⦄
        (k : Z ⟶ j.left) (a : Z ⟶ A) (hk : yoneda.map a ≫ q = yoneda.map k ≫ j.hom) :
        gammaMap k (s.val (op j)) = gammaMap a (s.val (op (CostructuredArrow.mk q))) := by
      let c : CostructuredArrow yoneda F := CostructuredArrow.mk (yoneda.map k ≫ j.hom)
      let f : c ⟶ j := CostructuredArrow.homMk k rfl
      let g : c ⟶ CostructuredArrow.mk q := CostructuredArrow.homMk a hk
      exact (s.property f.op).trans (s.property g.op).symm
    refine Functor.sections_ext_iff.mpr fun j ↦ ?_
    have hA : s.val (op (CostructuredArrow.mk q)) = t.val (op (CostructuredArrow.mk q)) :=
      congrArg (fun r ↦ r.val (op ⟨CostructuredArrow.mk q, hqe⟩)) hst
    refine (existsUnique_extension hqs hqe _ (fun Z a a' haa ↦ ?_) j.unop).unique (h s j.unop)
      fun Z k a hk ↦ (h t j.unop k a hk).trans (congrArg (gammaMap a) hA.symm)
    exact h s (CostructuredArrow.mk q) a a' haa.symm
  · intro s
    let c₀ : SmallEtale B S hS F := ⟨CostructuredArrow.mk q, hqe⟩
    have hs ⦃Z : BigFppfOver B S hS⦄ (a a' : Z ⟶ A) (haa : yoneda.map a ≫ q = yoneda.map a' ≫ q) :
        gammaMap a (s.val (op c₀)) = gammaMap a' (s.val (op c₀)) :=
      gammaMap_globalFunctions_eq s c₀ c₀ a a' haa
    have h := existsUnique_extension hqs hqe (s.val (op c₀)) hs
    choose v hv using fun j ↦ (h j).exists
    refine ⟨⟨fun j ↦ v j.unop, fun {i j} f ↦ ?_⟩, Functor.sections_ext_iff.mpr fun c ↦ ?_⟩
    · refine (h j.unop).unique (fun Z k a hk ↦ ?_) (hv j.unop)
      refine (gammaMap_comp k f.unop.left _).symm.trans (hv i.unop _ a ?_)
      rw [hk, yoneda.map_comp, Category.assoc, CostructuredArrow.w]
    · exact (h c.unop.1).unique (hv c.unop.1) fun Z k a hk ↦
        gammaMap_globalFunctions_eq s c.unop c₀ k a hk.symm

/-- The isomorphism between the global functions on an algebraic space and the compatible families
of functions on all schemes over it, inverse to the restriction. -/
noncomputable def globalFunctionsChartEquiv (U : AlgebraicSpaces B S hS) :
    {e : globalFunctions' B S hS U.1 ≃+* chartFunctions B S hS U.1 //
      ∀ s, chartFunctionsToSmall B S hS U.1 (e s) = s} :=
  ⟨(RingEquiv.ofBijective _ (chartFunctionsToSmall_bijective B S hS U.1 U.property)).symm,
    fun s ↦ (RingEquiv.ofBijective _
      (chartFunctionsToSmall_bijective B S hS U.1 U.property)).apply_symm_apply s⟩

/-- The pullback of global functions along a morphism of algebraic spaces. -/
noncomputable def globalFunctionsMap {U V : AlgebraicSpaces B S hS} (f : V ⟶ U) :
    globalFunctions' B S hS U.1 →+* globalFunctions' B S hS V.1 :=
  (globalFunctionsChartEquiv B S hS V).val.symm.toRingHom.comp
    ((chartFunctionsMap B S hS f.hom).comp (globalFunctionsChartEquiv B S hS U).val.toRingHom)

/-- On all schemes over the source, the pullback of a global function is that of the family. -/
theorem globalFunctionsMap_chart {U V : AlgebraicSpaces B S hS} (f : V ⟶ U)
    (s : globalFunctions' B S hS U.1) :
    (globalFunctionsChartEquiv B S hS V).val (globalFunctionsMap B S hS f s) =
      chartFunctionsMap B S hS f.hom ((globalFunctionsChartEquiv B S hS U).val s) :=
  (globalFunctionsChartEquiv B S hS V).val.apply_symm_apply _

/-- The pullback along the identity is the identity. -/
@[simp] theorem globalFunctionsMap_id (U : AlgebraicSpaces B S hS) :
    globalFunctionsMap B S hS (𝟙 U) = RingHom.id (globalFunctions' B S hS U.1) := by
  refine RingHom.ext fun s ↦ ?_
  refine (globalFunctionsChartEquiv B S hS U).val.injective ?_
  rw [globalFunctionsMap_chart]
  ext j
  rfl

/-- The pullback along a composite is the composite of the pullbacks. -/
theorem globalFunctionsMap_comp {U V W : AlgebraicSpaces B S hS} (f : W ⟶ V) (g : V ⟶ U) :
    globalFunctionsMap B S hS (f ≫ g) =
      (globalFunctionsMap B S hS f).comp (globalFunctionsMap B S hS g) := by
  refine RingHom.ext fun s ↦ ?_
  refine (globalFunctionsChartEquiv B S hS W).val.injective ?_
  rw [globalFunctionsMap_chart, RingHom.comp_apply, globalFunctionsMap_chart,
    globalFunctionsMap_chart]
  ext j
  rfl

end AlgebraicGeometry.Space

end
