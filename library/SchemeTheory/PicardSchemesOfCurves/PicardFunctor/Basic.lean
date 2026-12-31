/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/RelativePicardFunctor.lean
StacksFrontier/AlgebraicGeometry/PicardScheme/PicardFunctor.lean
StacksFrontier/AlgebraicGeometry/PicardScheme/PicardSequenceLeftExactness.lean
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicardScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, texts,
proofs.
-/
module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.TopologiesOnSchemes.Fppf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Picard functor

Let $f \colon X \to S$ be a morphism of a big fppf site. The *Picard functor*
$\operatorname{Pic}_{X/S}$ is the fppf sheafification of $T \mapsto \operatorname{Pic}(X_T)$ on the
$S$-schemes $T$ of the site, where $X_T = X \times_S T$. It has values in abelian groups.

## Main definitions

* `DCAG.PicardFunctor.baseChange`: the scheme $X_T$, with `DCAG.PicardFunctor.baseChangeMap` and
  `DCAG.PicardFunctor.baseChangeProj` for the morphisms $X_T \to X_U$ and $X_T \to T$.
* `DCAG.PicardFunctor.picardPresheaf`: the presheaf $T \mapsto \operatorname{Pic}(X_T)$.
* `DCAG.PicardFunctor.picardFunctor`: the Picard functor.
* `DCAG.PicardFunctor.toPicardFunctorHom`: the homomorphism
  $\operatorname{Pic}(X_T) \to \operatorname{Pic}_{X/S}(T)$.
* `DCAG.PicardFunctor.picardScheme`: the Picard scheme, if the Picard functor is representable.

## Main results

* `DCAG.PicardFunctor.isSheaf_picardFunctor`: the Picard functor is an fppf sheaf.
* `DCAG.PicardFunctor.picardFunctorIsoPicardAddFunctor`: it is the presheaf of sets of the
  sheafification in abelian groups.

## Implementation notes

The site need not contain the schemes $X_T$; they are formed in the category of all schemes.
$\operatorname{Pic}(X_T)$ is a type of the universe `u + 1`, like the category of test schemes, so
that the sheafification exists without a condition of smallness.

## References

* [Stacks Project, Tag 0B9L](https://stacks.math.columbia.edu/tag/0B9L)
* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.PicardFunctor

variable (B : BigFppfSite.{u}) {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S)
  (f : B.obj hX ⟶ B.obj hS)

/-! ### The base change -/

/-- The base change `X_T = X ×_S T` of `X` to a test scheme `T`. -/
abbrev baseChange (T : BigFppfOver B S hS) : Scheme.{u} :=
  pullback (B.inclusion.map f) (B.inclusion.map T.hom)

/-- The morphism `X_T ⟶ X_U` induced by a morphism `T ⟶ U` of test schemes. -/
def baseChangeMap {T U : BigFppfOver B S hS} (g : T ⟶ U) :
    baseChange B hX hS f T ⟶ baseChange B hX hS f U :=
  pullback.map (B.inclusion.map f) (B.inclusion.map T.hom)
    (B.inclusion.map f) (B.inclusion.map U.hom)
    (𝟙 _) (B.inclusion.map g.left) (𝟙 _)
    (by simp)
    (by
      simp only [Category.comp_id, ← Functor.map_comp]
      exact congrArg (fun h ↦ B.inclusion.map h) (Over.w g).symm)

/-- The projection `X_T ⟶ T`. -/
abbrev baseChangeProj (T : BigFppfOver B S hS) :
    baseChange B hX hS f T ⟶ (BigFppfOver.toScheme B S hS).obj T :=
  pullback.snd (B.inclusion.map f) (B.inclusion.map T.hom)

/-- The identity of `T` induces the identity of `X_T`. -/
@[simp]
theorem baseChangeMap_id (T : BigFppfOver B S hS) :
    baseChangeMap B hX hS f (𝟙 T) = 𝟙 (baseChange B hX hS f T) := by
  simp only [baseChangeMap, Over.id_left]
  exact pullback.map_id

/-- A composite of morphisms of test schemes induces the composite of the morphisms. -/
theorem baseChangeMap_comp {T U V : BigFppfOver B S hS} (g : T ⟶ U) (h : U ⟶ V) :
    baseChangeMap B hX hS f (g ≫ h) =
      baseChangeMap B hX hS f g ≫ baseChangeMap B hX hS f h := by
  simp only [baseChangeMap, Over.comp_left, Functor.map_comp]
  rw [pullback.map_comp]
  simp

/-! ### The presheaf of Picard groups of the base changes -/

/-- The Picard group `Pic(X_T)`. -/
abbrev picardAt (T : BigFppfOver B S hS) : Type (u + 1) :=
  DCAG.Picard.ofScheme (baseChange B hX hS f T)

/-- The pullback `Pic(X_U) → Pic(X_T)` along a morphism `T ⟶ U` of test schemes. -/
abbrev picardMap {T U : BigFppfOver B S hS} (g : T ⟶ U) :
    picardAt B hX hS f U → picardAt B hX hS f T :=
  DCAG.Picard.schemePullbackClass (baseChangeMap B hX hS f g)

/-- The pullback `Pic(X_U) → Pic(X_T)` as a homomorphism of abelian groups. -/
abbrev picardMapHom {T U : BigFppfOver B S hS} (g : T ⟶ U) :
    picardAt B hX hS f U →+ picardAt B hX hS f T :=
  DCAG.Picard.schemePullbackClassHom (baseChangeMap B hX hS f g)

/-- The pullback along the identity is the identity. -/
theorem picardMap_id (T : BigFppfOver B S hS) (x : picardAt B hX hS f T) :
    picardMap B hX hS f (𝟙 T) x = x := by
  change DCAG.Picard.schemePullbackClass (baseChangeMap B hX hS f (𝟙 T)) x = x
  rw [baseChangeMap_id]
  exact DCAG.Picard.schemePullbackClass_id _ x

/-- The pullback along a composite is the composite of the pullbacks. -/
theorem picardMap_comp {T U V : BigFppfOver B S hS} (g : T ⟶ U) (h : U ⟶ V)
    (x : picardAt B hX hS f V) :
    picardMap B hX hS f (g ≫ h) x = picardMap B hX hS f g (picardMap B hX hS f h x) := by
  change DCAG.Picard.schemePullbackClass (baseChangeMap B hX hS f (g ≫ h)) x = _
  rw [baseChangeMap_comp]
  exact (DCAG.Picard.schemePullbackClass_comp _ _ x).symm

/-- The presheaf `T ↦ Pic(X_T)` on the `S`-schemes of the site. -/
@[stacks 0B9L "the presheaf of Picard groups of the base changes"]
def picardPresheaf : (BigFppfOver B S hS)ᵒᵖ ⥤ Type (u + 1) where
  obj T := picardAt B hX hS f T.unop
  map g := TypeCat.ofHom (picardMap B hX hS f g.unop)
  map_id T := ConcreteCategory.hom_ext _ _ (picardMap_id B hX hS f T.unop)
  map_comp g h := ConcreteCategory.hom_ext _ _ (picardMap_comp B hX hS f h.unop g.unop)

/-! ### The Picard functor -/

/-- The *Picard functor* `Pic_{X/S}`: the fppf sheafification of `T ↦ Pic(X_T)`. -/
@[stacks 0B9L "the Picard functor", sga "6 X 2.4" "definition of Pic_{X/S}", sga "6 XIII 3.1"]
def picardFunctor : (BigFppfOver B S hS)ᵒᵖ ⥤ Type (u + 1) :=
  sheafify (BigFppfOver.topology B S hS) (picardPresheaf B hX hS f)

/-- The canonical morphism from the presheaf `T ↦ Pic(X_T)` to the Picard functor. -/
def toPicardFunctor : picardPresheaf B hX hS f ⟶ picardFunctor B hX hS f :=
  toSheafify (BigFppfOver.topology B S hS) (picardPresheaf B hX hS f)

/-- The Picard functor is an fppf sheaf. -/
theorem isSheaf_picardFunctor :
    Presheaf.IsSheaf (BigFppfOver.topology B S hS) (picardFunctor B hX hS f) :=
  ((presheafToSheaf (BigFppfOver.topology B S hS)
    (Type (u + 1))).obj (picardPresheaf B hX hS f)).property

/-! ### The group law on the values of the Picard functor -/

/-- The presheaf `T ↦ Pic(X_T)` of abelian groups. -/
def picardAddPresheaf : (BigFppfOver B S hS)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj T := AddCommGrpCat.of (picardAt B hX hS f T.unop)
  map g := AddCommGrpCat.ofHom (picardMapHom B hX hS f g.unop)
  map_id T := by
    ext x
    exact picardMap_id B hX hS f T.unop x
  map_comp g h := by
    ext x
    exact picardMap_comp B hX hS f h.unop g.unop x

/-- The Picard functor with values in abelian groups: the fppf sheafification of `T ↦ Pic(X_T)` in
abelian groups. -/
@[sga "6 XIII 3.1", sga "7 IX 12.1"]
def picardAddFunctor : (BigFppfOver B S hS)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  sheafify (BigFppfOver.topology B S hS) (picardAddPresheaf B hX hS f)

/-- The canonical morphism from the presheaf `T ↦ Pic(X_T)` of abelian groups to its
sheafification. -/
def toPicardAddFunctor : picardAddPresheaf B hX hS f ⟶ picardAddFunctor B hX hS f :=
  toSheafify (BigFppfOver.topology B S hS) (picardAddPresheaf B hX hS f)

/-- The Picard functor is the presheaf of sets of the Picard functor with values in abelian
groups. -/
def picardFunctorIsoPicardAddFunctor :
    picardFunctor B hX hS f ≅ picardAddFunctor B hX hS f ⋙ forget AddCommGrpCat.{u + 1} :=
  sheafifyComposeIso (BigFppfOver.topology B S hS) (forget AddCommGrpCat.{u + 1})
    (picardAddPresheaf B hX hS f)

/-- The values of the Picard functor are abelian groups. -/
instance instAddCommGroupPicardFunctorObj (T : BigFppfOver B S hS) :
    AddCommGroup ((picardFunctor B hX hS f).obj (Opposite.op T)) :=
  ((picardFunctorIsoPicardAddFunctor B hX hS f).app (Opposite.op T)).toEquiv.addCommGroup

/-- The isomorphism `picardFunctorIsoPicardAddFunctor` is compatible with the canonical morphisms
from `T ↦ Pic(X_T)`. -/
theorem picardFunctorIsoPicardAddFunctor_hom_app_toPicardFunctor (T : BigFppfOver B S hS)
    (x : picardAt B hX hS f T) :
    (picardFunctorIsoPicardAddFunctor B hX hS f).hom.app (Opposite.op T)
        ((toPicardFunctor B hX hS f).app (Opposite.op T) x) =
      (toPicardAddFunctor B hX hS f).app (Opposite.op T) x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (sheafComposeIso_hom_fac (BigFppfOver.topology B S hS) (forget AddCommGrpCat.{u + 1})
      (picardAddPresheaf B hX hS f)) (Opposite.op T)) x

/-- The values of the two forms of the Picard functor are isomorphic as abelian groups. -/
def picardFunctorAddEquiv (T : BigFppfOver B S hS) :
    (picardFunctor B hX hS f).obj (Opposite.op T) ≃+
      (picardAddFunctor B hX hS f).obj (Opposite.op T) where
  toFun := ((picardFunctorIsoPicardAddFunctor B hX hS f).app (Opposite.op T)).toEquiv
  invFun := ((picardFunctorIsoPicardAddFunctor B hX hS f).app (Opposite.op T)).toEquiv.symm
  left_inv := Equiv.symm_apply_apply _
  right_inv := Equiv.apply_symm_apply _
  map_add' _ _ := Equiv.apply_symm_apply _ _

/-- The isomorphism `picardFunctorAddEquiv` is compatible with the canonical maps from
`Pic(X_T)`. -/
theorem picardFunctorAddEquiv_toPicardFunctor (T : BigFppfOver B S hS)
    (x : picardAt B hX hS f T) :
    picardFunctorAddEquiv B hX hS f T
        ((toPicardFunctor B hX hS f).app (Opposite.op T) x) =
      (toPicardAddFunctor B hX hS f).app (Opposite.op T) x :=
  picardFunctorIsoPicardAddFunctor_hom_app_toPicardFunctor B hX hS f T x

/-- The canonical map `Pic(X_T) → Pic_{X/S}(T)` sends zero to zero. -/
theorem toPicardFunctor_app_zero (T : BigFppfOver B S hS) :
    (toPicardFunctor B hX hS f).app (Opposite.op T) (0 : picardAt B hX hS f T) = 0 := by
  apply (picardFunctorAddEquiv B hX hS f T).injective
  rw [map_zero, picardFunctorAddEquiv_toPicardFunctor]
  exact map_zero _

/-- The canonical map `Pic(X_T) → Pic_{X/S}(T)` is additive. -/
theorem toPicardFunctor_app_add (T : BigFppfOver B S hS) (x y : picardAt B hX hS f T) :
    (toPicardFunctor B hX hS f).app (Opposite.op T) (x + y) =
      (toPicardFunctor B hX hS f).app (Opposite.op T) x +
        (toPicardFunctor B hX hS f).app (Opposite.op T) y := by
  apply (picardFunctorAddEquiv B hX hS f T).injective
  rw [map_add, picardFunctorAddEquiv_toPicardFunctor, picardFunctorAddEquiv_toPicardFunctor,
    picardFunctorAddEquiv_toPicardFunctor]
  exact map_add _ x y

/-- The canonical homomorphism `Pic(X_T) → Pic_{X/S}(T)`. -/
def toPicardFunctorHom (T : BigFppfOver B S hS) :
    picardAt B hX hS f T →+ (picardFunctor B hX hS f).obj (Opposite.op T) where
  toFun := (toPicardFunctor B hX hS f).app (Opposite.op T)
  map_zero' := toPicardFunctor_app_zero B hX hS f T
  map_add' := toPicardFunctor_app_add B hX hS f T

/-- The homomorphism `toPicardFunctorHom` is the canonical morphism `toPicardFunctor` at `T`. -/
theorem toPicardFunctorHom_apply (T : BigFppfOver B S hS) (x : picardAt B hX hS f T) :
    toPicardFunctorHom B hX hS f T x = (toPicardFunctor B hX hS f).app (Opposite.op T) x :=
  rfl

/-- The canonical map to the Picard functor commutes with the pullback along a morphism of test
schemes. -/
theorem toPicardFunctor_app_naturality {T U : BigFppfOver B S hS} (g : T ⟶ U)
    (x : picardAt B hX hS f U) :
    (toPicardFunctor B hX hS f).app (Opposite.op T) (picardMap B hX hS f g x) =
      (picardFunctor B hX hS f).map (Opposite.op g)
        ((toPicardFunctor B hX hS f).app (Opposite.op U) x) :=
  ConcreteCategory.congr_hom
    ((toPicardFunctor B hX hS f).naturality (Opposite.op g)) x

/-- The canonical homomorphisms `Pic(X_T) → Pic_{X/S}(T)` commute with the pullback along a
morphism of test schemes. -/
theorem map_toPicardFunctorHom {T U : BigFppfOver B S hS} (g : T ⟶ U) (x : picardAt B hX hS f U) :
    (picardFunctor B hX hS f).map g.op (toPicardFunctorHom B hX hS f U x) =
      toPicardFunctorHom B hX hS f T (picardMapHom B hX hS f g x) :=
  (toPicardFunctor_app_naturality B hX hS f g x).symm

/-- Two elements of `Pic_{X/S}(T)` that agree on the members of a covering family of `T` are
equal. -/
theorem eq_of_forall_map_eq {T : BigFppfOver B S hS} {ι : Type*} {U : ι → BigFppfOver B S hS}
    (g : ∀ i, U i ⟶ T) (hg : Sieve.ofArrows U g ∈ BigFppfOver.topology B S hS T)
    {x y : (picardFunctor B hX hS f).obj (Opposite.op T)}
    (h : ∀ i, (picardFunctor B hX hS f).map (g i).op x =
      (picardFunctor B hX hS f).map (g i).op y) : x = y := by
  have hs := ((isSheaf_iff_isSheaf_of_type _ _).1 (isSheaf_picardFunctor B hX hS f)) _ hg
  refine hs.isSeparatedFor.ext ?_
  rintro V _ ⟨W, a, _, ⟨i⟩, rfl⟩
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h i]

/-- A Picard class of `X_T` that is trivial on the base changes to the members of a covering family
of `T` is zero in `Pic_{X/S}(T)`. -/
theorem toPicardFunctorHom_eq_zero_of_forall {T : BigFppfOver B S hS} {ι : Type*}
    {U : ι → BigFppfOver B S hS} (g : ∀ i, U i ⟶ T)
    (hg : Sieve.ofArrows U g ∈ BigFppfOver.topology B S hS T) (x : picardAt B hX hS f T)
    (h : ∀ i, picardMapHom B hX hS f (g i) x = 0) : toPicardFunctorHom B hX hS f T x = 0 := by
  rw [← map_zero (toPicardFunctorHom B hX hS f T)]
  refine eq_of_forall_map_eq B hX hS f g hg fun i ↦ ?_
  rw [map_toPicardFunctorHom, map_toPicardFunctorHom, h i, map_zero, map_zero, map_zero]

/-! ### The Picard scheme -/

section Representable

variable [(picardFunctor B hX hS f).IsRepresentable]

/-- **The Picard scheme** `Pic_{X/S}`, as an object of the site over `S`: it represents the Picard
functor, if this is representable. -/
abbrev picardSchemeOver : BigFppfOver B S hS := (picardFunctor B hX hS f).reprX

/-- The scheme `Pic_{X/S}`. -/
abbrev picardScheme : Scheme.{u} := B.inclusion.obj (picardSchemeOver B hX hS f).left

/-- The bijection `Hom_S(T, Pic_{X/S}) ≃ Pic_{X/S}(T)`. -/
abbrev picardHomEquiv {T : BigFppfOver B S hS} :
    (T ⟶ picardSchemeOver B hX hS f) ≃ (picardFunctor B hX hS f).obj (Opposite.op T) :=
  (picardFunctor B hX hS f).representableBy.homEquiv

end Representable

/-- A morphism of test schemes as a morphism of schemes over `S`. -/
abbrev testMap {T U : BigFppfOver B S hS} (t : T ⟶ U) :
    (Over.mk (B.inclusion.map T.hom) : Over (B.inclusion.obj (B.obj hS))) ⟶
      Over.mk (B.inclusion.map U.hom) :=
  Over.homMk (B.inclusion.map t.left) (by
    simp only [Over.mk_hom, ← Functor.map_comp, Over.w])

end DCAG.PicardFunctor

end
