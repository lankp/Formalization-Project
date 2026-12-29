/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.SheafFlatCover
public import Preliminaries.Tags.StacksAttribute

/-!
# Tensoring a finitely presented sheaf of modules with a coherent one

Stacks 01CE: on a ringed space, the tensor product of a sheaf of modules of finite
presentation with a coherent sheaf of modules is coherent. The proof in the source is local:
over an open `U` on which `F` has a finite presentation
`𝒪_U^{⊕ ι} → 𝒪_U^{⊕ σ} → F|_U → 0`, right exactness of the tensor product presents
`(F ⊗ G)|_U` as the cokernel of a map `G|_U^{⊕ ι} → G|_U^{⊕ σ}`, and coherence then follows
from the closure properties of Stacks 01BY.

`Preliminaries.ModulesOnSites.Sheaf.CoherentSite` supplies those closure properties
over an arbitrary site, and `Preliminaries.ModulesOnSites.Sheaf.SheafFlatCover`
supplies right exactness of the tensor product. What was missing, and is built here, is the
step that moves between the two: **the tensor product of sheaves of modules commutes with
restriction to a slice site**, so that a presentation of `F|_U` may be tensored *on the slice
site over `U`* and the answer recognized as the restriction of `F ⊗ G`.

The tensor product used is `DCAG.SheafOfModules.Tensor.sheafTensor`, "forget to presheaves of
modules, take the objectwise tensor product `DCAG.presheafTensorObj`, sheafify", tensored on the
right
by a fixed factor as `(sheafTensor O).flip.obj G`; see the implementation notes for the relation
to the other spellings of the tensor product of sheaves of modules on this branch.

## Main definitions

* `DCAG.TensorCoherence.overWhisker` is a morphism of presheaves on a site, restricted along
  `Over.forget U` to the slice site over `U`.
* `DCAG.TensorCoherence.presheafOver` is the restriction of presheaves of modules to the
  slice site over `U`, and `DCAG.TensorCoherence.tensorOverPresheafIso` identifies the
  objectwise tensor product of two restrictions with the restriction of the objectwise tensor
  product; on sections it is the identity.
* `DCAG.TensorCoherence.tensorOverUnit` is the sheafification unit of the objectwise tensor
  product, restricted to the slice site, and `DCAG.TensorCoherence.tensorSheafOverHom` the
  morphism adjoint to it.
* `DCAG.TensorCoherence.tensorObjMonoidalIso` identifies `DCAG.presheafTensorObj` with Mathlib's
  monoidal product of presheaves of modules, and `DCAG.TensorCoherence.tensorObjUnitIso`,
  `DCAG.TensorCoherence.tensorSheafUnitIso` are the resulting left unit constraints for the
  objectwise tensor product and for the tensor product of sheaves of modules.

## Main results

* `DCAG.TensorCoherence.isLocallyInjective_overWhisker'` and
  `isLocallySurjective_overWhisker'`: **local injectivity and local surjectivity of a morphism
  of presheaves restrict to a slice site.** A sieve of `Over U` is covering for `J.over U`
  exactly when its image under `Over.forget U` is covering for `J`, and the equalizer sieve,
  respectively image sieve, of a section over `Z : Over U` for the restricted morphism is the
  preimage of the corresponding sieve over `Z.left`.
* `DCAG.TensorCoherence.isIso_sheafificationHomEquiv_symm`: **a locally bijective morphism
  from a presheaf of modules into a sheaf of modules exhibits the latter as the sheafification
  of the former.** `isIso_sheafificationAdjunction_homEquiv_symm` and
  `isIso_sheafificationForgetAdjunction_homEquiv_symm` are its forms for the sealed
  sheafification `DCAG.SheafOfModules.Tensor.sheafification` underlying the tensor product.
* `DCAG.TensorCoherence.tensorSheafOverIso`: **the tensor product of sheaves of modules
  commutes with restriction to a slice site**, `(F ⊗ G)|_U ≅ F|_U ⊗ G|_U`. This is the
  comparison that the previous two results produce: the objectwise tensor product commutes with
  restriction on the nose, and the restricted sheafification unit is still locally bijective, so
  it exhibits `(F ⊗ G)|_U` as the sheafification of the objectwise tensor product of the
  restrictions.

## Implementation notes

**Which tensor product.** Stacks 01CE is stated in this library for three mutually isomorphic
but distinct constructions: `DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf`,
`DCAG.SheafOfModules.TensorSheafification.tensorSheaf` and
`DCAG.SheafOfModules.Tensor.sheafTensor`. This file uses the last. The reason is
not taste: right exactness of the tensor product of sheaves of modules is already proved in
this library only for the right-handed `(sheafTensor O).flip.obj G`
(`DCAG.preservesColimitsOfSize_sheafTensorRight`), and that is one of the two inputs to the
argument. The two other constructions sheafify a presheaf whose sections over `U` are the same
tensor product `F(U) ⊗_{𝒪(U)} G(U)` with the same restriction maps on pure tensors, so each is
isomorphic to this one by the objectwise identity, in the shape in which
`tensorObjMonoidalIso` below writes that isomorphism for Mathlib's monoidal product. Those two
comparisons are not stated here because `DCAG.SheafOfModules.TensorStalkRingedSpace` carries a
  forty-module import list with
no business in a foundation module.

**Why the module universe equals the ring universe.** `DCAG.presheafTensorObj` keeps the two module
universes independent of each other and of the ring universe, and so do the restriction results
of the first two sections. From `tensorObjUnitIso` onwards they must coincide: the left unit
constraint is taken from Mathlib's monoidal structure on presheaves of modules, which is
declared only for `PresheafOfModules.{u} (R ⋙ forget₂ _ _)` with `R : Cᵒᵖ ⥤ CommRingCat.{u}`,
and `SheafOfModules.IsFiniteType` — hence coherence — is likewise declared in Mathlib only for
`SheafOfModules.{u} R` with `R : Sheaf J RingCat.{u}`. Decoupling either is a change to
Mathlib. The site universes `u` and `v` stay independent throughout.

**`HasSheafCompose` is assumed rather than derived.** `DCAG.commRingSheafToRingSheaf`, the
sheaf of rings underlying a sheaf of commutative rings, is `sheafCompose J (forget₂ _ _)`
applied to it, so every statement about `DCAG.SheafOfModules.Tensor.sheafTensor` carries
`J.HasSheafCompose (forget₂ CommRingCat RingCat)`; the slice-site statements carry it for each
`J.over U` as well. On the site of opens of a topological space these are true but are not
found by instance search within the default heartbeat budget, which is why the space-level
section assumes them as instance arguments instead of discharging them.

**The explicit-hypothesis variants.** `isLocallyInjective_overWhisker'`,
`isLocallySurjective_overWhisker'`, `isLocallyInjective_of_fac`, `isLocallySurjective_of_fac`
and `isCoherent_of_iso'` take as explicit arguments what their instance-argument forms take by
synthesis. Two separate reasons force this. The universe parameters of
`DCAG.SheafOfModules.Site.IsCoherent` precede its instance arguments, so an application whose
expected type is not yet known has them defaulted to `0`; and the objects through which the
restricted sheafification unit factors agree only up to unfolding `PresheafOfModules.pushforward`,
which instance search, running at reducible transparency, will not do.

## References

* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 03EX](https://stacks.math.columbia.edu/tag/03EX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe t v u w

namespace DCAG.TensorCoherence

section Restriction

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {D : Type*} [Category D] {FD : D → D → Type*} {CD : D → Type t}
  [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory.{t} D FD]
  {F₁ F₂ : Cᵒᵖ ⥤ D} (φ : F₁ ⟶ F₂) (U : C)

/-- The restriction of `φ` to the slice site over `U`. -/
abbrev overWhisker : (Over.forget U).op ⋙ F₁ ⟶ (Over.forget U).op ⋙ F₂ :=
  Functor.whiskerLeft (Over.forget U).op φ

/-- **Local injectivity restricts to a slice site.** The equalizer sieve of two sections of
`F₁` over `Z : Over U` is the preimage under `Over.forget U` of the equalizer sieve of the same
two sections of `F₁` over `Z.left`, and a sieve of the slice site is covering exactly when its
image under `Over.forget U` is. -/
theorem isLocallyInjective_overWhisker' (h : Presheaf.IsLocallyInjective J φ) :
    Presheaf.IsLocallyInjective (J.over U) (overWhisker φ U) where
  equalizerSieve_mem {Z} x y hxy :=
    J.overEquiv_symm_mem_over Z.unop (Presheaf.equalizerSieve (F := F₁) x y)
      (h.equalizerSieve_mem x y hxy)

/-- **Local surjectivity restricts to a slice site.** -/
theorem isLocallySurjective_overWhisker' (h : Presheaf.IsLocallySurjective J φ) :
    Presheaf.IsLocallySurjective (J.over U) (overWhisker φ U) where
  imageSieve_mem {Z} s :=
    J.overEquiv_symm_mem_over Z (Presheaf.imageSieve φ s) (h.imageSieve_mem s)

instance isLocallyInjective_overWhisker [Presheaf.IsLocallyInjective J φ] :
    Presheaf.IsLocallyInjective (J.over U) (overWhisker φ U) :=
  isLocallyInjective_overWhisker' J φ U inferInstance

instance isLocallySurjective_overWhisker [Presheaf.IsLocallySurjective J φ] :
    Presheaf.IsLocallySurjective (J.over U) (overWhisker φ U) :=
  isLocallySurjective_overWhisker' J φ U inferInstance

/-- Local injectivity of a composite, with the factorization supplied explicitly. -/
theorem isLocallyInjective_of_fac {F₃ : Cᵒᵖ ⥤ D} {ψ : F₂ ⟶ F₃} {φψ : F₁ ⟶ F₃}
    (fac : φ ≫ ψ = φψ) (hφ : Presheaf.IsLocallyInjective J φ)
    (hψ : Presheaf.IsLocallyInjective J ψ) : Presheaf.IsLocallyInjective J φψ := by
  subst fac
  have := hφ
  have := hψ
  infer_instance

/-- Local surjectivity of a composite, with the factorization supplied explicitly. -/
theorem isLocallySurjective_of_fac {F₃ : Cᵒᵖ ⥤ D} {ψ : F₂ ⟶ F₃} {φψ : F₁ ⟶ F₃}
    (fac : φ ≫ ψ = φψ) (hφ : Presheaf.IsLocallySurjective J φ)
    (hψ : Presheaf.IsLocallySurjective J ψ) : Presheaf.IsLocallySurjective J φψ := by
  subst fac
  have := hφ
  have := hψ
  infer_instance

end Restriction

section Uniqueness

/-- For an adjunction whose counit is an isomorphism, the morphism adjoint to `g` is an
isomorphism as soon as the image of `g` under the left adjoint is. -/
theorem isIso_homEquiv_symm {D : Type*} [Category D] {E : Type*} [Category E]
    {L : D ⥤ E} {G : E ⥤ D} (adj : L ⊣ G) [IsIso adj.counit] {X : D} {Y : E}
    (g : X ⟶ G.obj Y) (hg : IsIso (L.map g)) : IsIso ((adj.homEquiv X Y).symm g) := by
  have := hg
  rw [Adjunction.homEquiv_counit]
  infer_instance

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{w}} {R : Sheaf J RingCat.{w}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- A locally bijective morphism from a presheaf of modules into (the restriction of scalars of)
a sheaf of modules exhibits the latter as the sheafification of the former. -/
theorem isIso_sheafificationHomEquiv_symm {P : PresheafOfModules.{w} R₀}
    {T : SheafOfModules.{w} R}
    (u : P ⟶ (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars α).obj T)
    (hinj : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R₀).map u))
    (hsurj : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R₀).map u)) :
    IsIso ((PresheafOfModules.sheafificationHomEquiv α).symm u) := by
  have := hinj
  have := hsurj
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf.{w} R),
    PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm]
  have h : IsIso ((presheafToSheaf J AddCommGrpCat.{w}).map
      ((PresheafOfModules.toPresheaf R₀).map u)) :=
    (J.W_iff _).1 (J.W_of_isLocallyBijective _)
  exact isIso_homEquiv_symm _ _ h

end Uniqueness

section SealedUniqueness

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}} [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- **A locally bijective morphism from a presheaf of modules into a sheaf of modules exhibits
the latter as the sealed sheafification of the former:** the form of
`isIso_sheafificationHomEquiv_symm` for `DCAG.SheafOfModules.Tensor.sheafificationAdjunction`. -/
theorem isIso_sheafificationAdjunction_homEquiv_symm
    {P : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj}
    {T : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    (u : P ⟶ (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 _)).obj T)
    (hinj : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map u))
    (hsurj : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map u)) :
    IsIso (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction O).homEquiv P T).symm u) := by
  have := hinj
  have := hsurj
  refine isIso_homEquiv_symm _ u ?_
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf.{w} _), ← Functor.comp_map,
    NatIso.isIso_map_iff (DCAG.SheafOfModules.Tensor.sheafificationCompToSheaf O) u]
  exact (J.W_iff _).1 (J.W_of_isLocallyBijective _)

/-- The morphism out of the sealed sheafification adjoint to `u` along
`DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction` is the one adjoint to `u` along
`DCAG.SheafOfModules.Tensor.sheafificationAdjunction`, after restricting scalars along the
identity. -/
lemma sheafificationForgetAdjunction_homEquiv_symm_apply
    {P : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj}
    {T : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    (u : P ⟶ (SheafOfModules.forget _).obj T) :
    ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).homEquiv P T).symm u =
      ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction O).homEquiv P T).symm
        (u ≫ (DCAG.SheafOfModules.Tensor.forgetCompRestrictScalarsIdIso O).inv.app T) :=
  Adjunction.homEquiv_ofNatIsoRight_symm_apply _ _ u

/-- **A locally bijective morphism from a presheaf of modules into a sheaf of modules exhibits
the latter as the sealed sheafification of the former:** the form of
`isIso_sheafificationAdjunction_homEquiv_symm` for
`DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction`, whose right adjoint is the plain
forgetful functor. -/
theorem isIso_sheafificationForgetAdjunction_homEquiv_symm
    {P : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj}
    {T : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    (u : P ⟶ (SheafOfModules.forget _).obj T)
    (hinj : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map u))
    (hsurj : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map u)) :
    IsIso (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).homEquiv P T).symm
      u) := by
  have := hinj
  have := hsurj
  rw [sheafificationForgetAdjunction_homEquiv_symm_apply]
  refine isIso_sheafificationAdjunction_homEquiv_symm _ ?_ ?_ <;>
  · rw [Functor.map_comp]
    infer_instance

/-- The unit of `DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction` is locally
injective. -/
theorem isLocallyInjective_sheafificationForgetAdjunction_unit_app
    (M : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    PresheafOfModules.IsLocallyInjective J
      ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).unit.app M) := by
  rw [DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app,
    PresheafOfModules.IsLocallyInjective, Functor.map_comp]
  infer_instance

/-- The unit of `DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction` is locally
surjective. -/
theorem isLocallySurjective_sheafificationForgetAdjunction_unit_app
    (M : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    PresheafOfModules.IsLocallySurjective J
      ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).unit.app M) := by
  rw [DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app,
    PresheafOfModules.IsLocallySurjective, Functor.map_comp]
  infer_instance

end SealedUniqueness

section TensorOver

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}

/-- The restriction of presheaves of modules to the slice site over `U`. -/
noncomputable abbrev presheafOver (U : C) :
    PresheafOfModules.{w} (DCAG.ringPresheaf O.obj) ⥤
      PresheafOfModules.{w} (DCAG.ringPresheaf ((Over.forget U).op ⋙ O.obj)) :=
  PresheafOfModules.pushforward (F := Over.forget U)
    (𝟙 (DCAG.ringPresheaf ((Over.forget U).op ⋙ O.obj)))

/-- The comparison identifying the objectwise tensor product of the restrictions to the slice
site over `U` with the restriction of the objectwise tensor product. On sections it is the
identity. -/
noncomputable def tensorOverPresheafIso (U : C)
    (P Q : PresheafOfModules.{w} (DCAG.ringPresheaf O.obj)) :
    DCAG.presheafTensorObj ((presheafOver U).obj P) ((presheafOver U).obj Q) ≅
      (presheafOver U).obj (DCAG.presheafTensorObj P Q) :=
  PresheafOfModules.isoMk (fun _ => Iso.refl _) (by intros; rfl)

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ U : C, (J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  (F G : SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O))

/-- The morphism of presheaves of modules adjoint to `tensorSheafOverHom`: the sheafification
unit of the objectwise tensor product, restricted to the slice site over `U`. -/
noncomputable def tensorOverUnit (U : C) :
    DCAG.presheafTensorObj ((presheafOver U).obj F.val) ((presheafOver U).obj G.val) ⟶
      (SheafOfModules.forget _).obj
        ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj G).obj
          F).over U) :=
  (tensorOverPresheafIso U F.val G.val).hom ≫
    (presheafOver U).map ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).unit.app
      (DCAG.presheafTensorObj F.val G.val))

/-- **The tensor product of sheaves of modules commutes with restriction to a slice site.**
The comparison morphism, adjoint to the restricted sheafification unit. -/
noncomputable def tensorSheafOverHom (U : C) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{max u v, v, w, w, w} (O.over U)).flip.obj
        (G.over U)).obj (F.over U) ⟶
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj G).obj F).over U :=
  ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction (O.over U)).homEquiv _ _).symm
    (tensorOverUnit F G U)

omit [∀ U : C, (J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}] in
/-- The factorization of the restricted sheafification unit through the comparison of the two
objectwise tensor products. -/
lemma toPresheaf_map_tensorOverUnit (U : C) :
    (PresheafOfModules.toPresheaf (DCAG.ringPresheaf ((Over.forget U).op ⋙ O.obj))).map
        (tensorOverPresheafIso U F.val G.val).hom ≫
      overWhisker ((PresheafOfModules.toPresheaf (DCAG.commRingSheafToRingSheaf O).obj).map
        ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).unit.app
          (DCAG.presheafTensorObj F.val G.val))) U =
      (PresheafOfModules.toPresheaf _).map (tensorOverUnit F G U) :=
  ((PresheafOfModules.toPresheaf _).map_comp (tensorOverPresheafIso U F.val G.val).hom
    ((presheafOver U).map ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).unit.app
      (DCAG.presheafTensorObj F.val G.val)))).symm

instance isIso_tensorSheafOverHom (U : C) : IsIso (tensorSheafOverHom F G U) := by
  have h₁ : Presheaf.IsLocallyInjective (J.over U)
      ((PresheafOfModules.toPresheaf (DCAG.ringPresheaf ((Over.forget U).op ⋙ O.obj))).map
        (tensorOverPresheafIso U F.val G.val).hom) := inferInstance
  have h₂ : Presheaf.IsLocallySurjective (J.over U)
      ((PresheafOfModules.toPresheaf (DCAG.ringPresheaf ((Over.forget U).op ⋙ O.obj))).map
        (tensorOverPresheafIso U F.val G.val).hom) := inferInstance
  exact isIso_sheafificationForgetAdjunction_homEquiv_symm (O := O.over U) (tensorOverUnit F G U)
    (isLocallyInjective_of_fac (J.over U) _ (toPresheaf_map_tensorOverUnit F G U) h₁
      (isLocallyInjective_overWhisker' J _ U
        (isLocallyInjective_sheafificationForgetAdjunction_unit_app
          (DCAG.presheafTensorObj F.val G.val))))
    (isLocallySurjective_of_fac (J.over U) _ (toPresheaf_map_tensorOverUnit F G U) h₂
      (isLocallySurjective_overWhisker' J _ U
        (isLocallySurjective_sheafificationForgetAdjunction_unit_app
          (DCAG.presheafTensorObj F.val G.val))))

/-- **The tensor product of sheaves of modules commutes with restriction to a slice site.** -/
noncomputable def tensorSheafOverIso (U : C) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{max u v, v, w, w, w} (O.over U)).flip.obj
        (G.over U)).obj (F.over U) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj G).obj F).over U :=
  asIso (tensorSheafOverHom F G U)

end TensorOver

section Unitor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}

/-- **Mathlib's monoidal product of presheaves of modules is the objectwise tensor product
`DCAG.presheafTensorObj`.** On sections both are the tensor product of the modules of sections, and
both restriction maps send a pure tensor to the tensor of the restrictions, so the comparison
is the identity on sections. -/
noncomputable def tensorObjMonoidalIso
    (P Q : PresheafOfModules.{w} (DCAG.ringPresheaf O.obj)) :
    DCAG.presheafTensorObj P Q ≅ MonoidalCategory.tensorObj P Q :=
  PresheafOfModules.isoMk (fun _ => Iso.refl _) (by
    intro X Y f
    refine ModuleCat.hom_ext (TensorProduct.ext (by ext x y; rfl)))

/-- **The unit of the objectwise tensor product.** -/
noncomputable def tensorObjUnitIso (Q : PresheafOfModules.{w} (DCAG.ringPresheaf O.obj)) :
    DCAG.presheafTensorObj (PresheafOfModules.unit (DCAG.ringPresheaf O.obj)) Q ≅ Q :=
  tensorObjMonoidalIso _ Q ≪≫ MonoidalCategory.leftUnitor Q

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- **The unit of the tensor product of sheaves of modules:** `𝒪 ⊗ G ≅ G`. -/
noncomputable def tensorSheafUnitIso
    (G : SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj G)).obj
        (SheafOfModules.unit (DCAG.commRingSheafToRingSheaf O)) ≅ G :=
  DCAG.SheafOfModules.Tensor.sheafTensorObjIso O _ G ≪≫
    (DCAG.moduleSheafification O).mapIso (tensorObjUnitIso G.val) ≪≫ DCAG.sheafifyValIso O G

end Unitor

end DCAG.TensorCoherence

end
