/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CompositionMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluatingSections
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplex

/-!
# The composition of internal Hom complexes on a ringed site

Let $K$, $L$ and $M$ be complexes of modules on a ringed site $(\mathcal C, \mathcal O)$.  The
composition of homogeneous local sections defines a morphism of complexes of $\mathcal O$-modules

$$\mathrm{Tot}(\mathcal Hom^\bullet(L, M) \otimes \mathcal Hom^\bullet(K, L)) \to \mathcal
Hom^\bullet(K, M),$$

which sends $\beta \otimes \gamma$ to $\beta \circ \gamma$, without a sign.

## Main definitions

* `AlgebraicGeometry.RingedSite.compositionSection`: the composite of two homogeneous local
  sections.
* `AlgebraicGeometry.RingedSite.compositionMap`: the morphism of complexes.

## Main results

* `AlgebraicGeometry.RingedSite.compositionSection_d`: the Leibniz rule.
* `AlgebraicGeometry.RingedSite.compositionMap_tensorTotalSection`: the values of `compositionMap`.

## References

* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite CochainComplex.HomComplex

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

section Sections

variable
  {K L M : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}

/-- The cochain $\beta \circ \gamma$ from $K|_U$ to $M|_U$, for $\beta \in \mathcal Hom^p(L, M)(U)$
and $\gamma \in \mathcal Hom^q(K, L)(U)$. -/
noncomputable def compositionCochain (U : X.C) (p q n : ℤ) (hn : p + q = n)
    (β : ((sheafHomComplex X L M).obj.X p).val.obj (op U))
    (γ : ((sheafHomComplex X K L).obj.X q).val.obj (op U)) :
    Cochain (restrictComplex X K U) (restrictComplex X M U) n :=
  Cochain.comp ((sheafHomComplex X K L).sectionsEquiv U q γ)
    ((sheafHomComplex X L M).sectionsEquiv U p β) (by lia)

/-- The section $\beta \circ \gamma$ of $\mathcal Hom^n(K, M)$ over $U$, for
$\beta \in \mathcal Hom^p(L, M)(U)$ and $\gamma \in \mathcal Hom^q(K, L)(U)$ with $p + q = n$. -/
noncomputable def compositionSection (U : X.C) (p q n : ℤ) (hn : p + q = n)
    (β : ((sheafHomComplex X L M).obj.X p).val.obj (op U))
    (γ : ((sheafHomComplex X K L).obj.X q).val.obj (op U)) :
    ((sheafHomComplex X K M).obj.X n).val.obj (op U) :=
  ((sheafHomComplex X K M).sectionsEquiv U n).symm (compositionCochain X U p q n hn β γ)

/-- The cochain of `compositionSection` is `compositionCochain`. -/
lemma compositionSection_cochain (U : X.C) (p q n : ℤ) (hn : p + q = n)
    (β : ((sheafHomComplex X L M).obj.X p).val.obj (op U))
    (γ : ((sheafHomComplex X K L).obj.X q).val.obj (op U)) :
    (sheafHomComplex X K M).sectionsEquiv U n (compositionSection X U p q n hn β γ) =
      compositionCochain X U p q n hn β γ :=
  ((sheafHomComplex X K M).sectionsEquiv U n).apply_symm_apply _

/-- The value of $\beta \circ \gamma$ at a section $x$ over $V \to U$ is $\beta(\gamma(x))$. -/
lemma compositionSection_applyOver (U V : X.C) (i : V ⟶ U) (p q n r s t : ℤ) (hn : p + q = n)
    (hrs : r + q = s) (hst : s + p = t)
    (β : ((sheafHomComplex X L M).obj.X p).val.obj (op U))
    (γ : ((sheafHomComplex X K L).obj.X q).val.obj (op U)) (x : (K.X r).val.obj (op V)) :
    applyHomSectionOver X (sheafHomComplex X K M) U V i n r t (by lia)
        (compositionSection X U p q n hn β γ) x =
      applyHomSectionOver X (sheafHomComplex X L M) U V i p s t hst β
        (applyHomSectionOver X (sheafHomComplex X K L) U V i q r s hrs γ x) := by
  have h := congrArg (fun c : Cochain (restrictComplex X K U) (restrictComplex X M U) n ↦
    (c.v r t (by lia)).val.app (op (Over.mk i)) x)
    (compositionSection_cochain X U p q n hn β γ)
  exact h.trans (congrArg (fun f : (restrictComplex X K U).X r ⟶ (restrictComplex X M U).X t ↦
    f.val.app (op (Over.mk i)) x) (Cochain.comp_v _ _ (show q + p = n by lia) r s t hrs hst))

/-- The value of $\beta \circ \gamma$ at $x$, with the intermediate degree written $r + q$. -/
private lemma compositionSection_applyOver_add (U V : X.C) (i : V ⟶ U) (p q n r t : ℤ)
    (hn : p + q = n) (hrt : r + n = t)
    (β : ((sheafHomComplex X L M).obj.X p).val.obj (op U))
    (γ : ((sheafHomComplex X K L).obj.X q).val.obj (op U)) (x : (K.X r).val.obj (op V)) :
    applyHomSectionOver X (sheafHomComplex X K M) U V i n r t hrt
        (compositionSection X U p q n hn β γ) x =
      applyHomSectionOver X (sheafHomComplex X L M) U V i p (r + q) t (by lia) β
        (applyHomSectionOver X (sheafHomComplex X K L) U V i q r (r + q) rfl γ x) :=
  compositionSection_applyOver X U V i p q n r (r + q) t hn rfl (by lia) β γ x

/-- $(\beta + \beta') \circ \gamma = \beta \circ \gamma + \beta' \circ \gamma$. -/
lemma compositionSection_add_left (U : X.C) (p q n : ℤ) (hn : p + q = n)
    (β β' : ((sheafHomComplex X L M).obj.X p).val.obj (op U))
    (γ : ((sheafHomComplex X K L).obj.X q).val.obj (op U)) :
    compositionSection X U p q n hn (β + β') γ =
      compositionSection X U p q n hn β γ + compositionSection X U p q n hn β' γ := by
  refine homSection_ext X (sheafHomComplex X K M) U n fun r t hrt V i x ↦ ?_
  rw [applyHomSectionOver_add_left, compositionSection_applyOver_add,
    compositionSection_applyOver_add, compositionSection_applyOver_add,
    applyHomSectionOver_add_left]

/-- $\beta \circ (\gamma + \gamma') = \beta \circ \gamma + \beta \circ \gamma'$. -/
lemma compositionSection_add_right (U : X.C) (p q n : ℤ) (hn : p + q = n)
    (β : ((sheafHomComplex X L M).obj.X p).val.obj (op U))
    (γ γ' : ((sheafHomComplex X K L).obj.X q).val.obj (op U)) :
    compositionSection X U p q n hn β (γ + γ') =
      compositionSection X U p q n hn β γ + compositionSection X U p q n hn β γ' := by
  refine homSection_ext X (sheafHomComplex X K M) U n fun r t hrt V i x ↦ ?_
  rw [applyHomSectionOver_add_left, compositionSection_applyOver_add,
    compositionSection_applyOver_add, compositionSection_applyOver_add,
    applyHomSectionOver_add_left, applyHomSectionOver_add_right]

/-- $(c \beta) \circ \gamma = c (\beta \circ \gamma)$ for $c \in \mathcal O(U)$. -/
lemma compositionSection_smul_left (U : X.C) (p q n : ℤ) (hn : p + q = n)
    (c : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op U))
    (β : ((sheafHomComplex X L M).obj.X p).val.obj (op U))
    (γ : ((sheafHomComplex X K L).obj.X q).val.obj (op U)) :
    compositionSection X U p q n hn (c • β) γ = c • compositionSection X U p q n hn β γ := by
  refine homSection_ext X (sheafHomComplex X K M) U n fun r t hrt V i x ↦ ?_
  rw [applyHomSectionOver_smul_left, compositionSection_applyOver_add,
    compositionSection_applyOver_add, applyHomSectionOver_smul_left]

/-- $\beta \circ (c \gamma) = c (\beta \circ \gamma)$ for $c \in \mathcal O(U)$. -/
lemma compositionSection_smul_right (U : X.C) (p q n : ℤ) (hn : p + q = n)
    (c : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op U))
    (β : ((sheafHomComplex X L M).obj.X p).val.obj (op U))
    (γ : ((sheafHomComplex X K L).obj.X q).val.obj (op U)) :
    compositionSection X U p q n hn β (c • γ) = c • compositionSection X U p q n hn β γ := by
  refine homSection_ext X (sheafHomComplex X K M) U n fun r t hrt V i x ↦ ?_
  rw [applyHomSectionOver_smul_left, compositionSection_applyOver_add,
    compositionSection_applyOver_add, applyHomSectionOver_smul_left, applyHomSectionOver_smul_right]

/-- Composition commutes with restriction along $V \to U$. -/
lemma compositionSection_restrict (U V : X.C) (i : V ⟶ U) (p q n : ℤ) (hn : p + q = n)
    (β : ((sheafHomComplex X L M).obj.X p).val.obj (op U))
    (γ : ((sheafHomComplex X K L).obj.X q).val.obj (op U)) :
    ((sheafHomComplex X K M).obj.X n).val.map i.op (compositionSection X U p q n hn β γ) =
      compositionSection X V p q n hn (((sheafHomComplex X L M).obj.X p).val.map i.op β)
        (((sheafHomComplex X K L).obj.X q).val.map i.op γ) := by
  refine homSection_ext X (sheafHomComplex X K M) V n fun r t hrt W g x ↦ ?_
  rw [compositionSection_applyOver_add X V W g p q n r t hn hrt
      (((sheafHomComplex X L M).obj.X p).val.map i.op β)
      (((sheafHomComplex X K L).obj.X q).val.map i.op γ) x,
    ← applyHomSectionOver_restrict_comp X (sheafHomComplex X K M) U V W i g n r t hrt,
    compositionSection_applyOver_add, applyHomSectionOver_restrict_comp,
    applyHomSectionOver_restrict_comp]

/-- The Leibniz rule for cochains: $d(\beta \circ \gamma) = d\beta \circ \gamma + (-1)^p \beta \circ
d\gamma$. -/
lemma compositionCochain_δ (U : X.C) (p q n n' : ℤ) (hn : p + q = n) (hn' : n + 1 = n')
    (β : ((sheafHomComplex X L M).obj.X p).val.obj (op U))
    (γ : ((sheafHomComplex X K L).obj.X q).val.obj (op U)) :
    δ n n' (compositionCochain X U p q n hn β γ) =
      compositionCochain X U (p + 1) q n' (by lia)
          (((sheafHomComplex X L M).obj.d p (p + 1)).val.app (op U) β) γ +
        p.negOnePow • compositionCochain X U p (q + 1) n' (by lia) β
          (((sheafHomComplex X K L).obj.d q (q + 1)).val.app (op U) γ) := by
  rw [compositionCochain, compositionCochain, compositionCochain,
    (sheafHomComplex X L M).sectionsEquiv_d, (sheafHomComplex X K L).sectionsEquiv_d]
  exact δ_comp _ _ _ (q + 1) (p + 1) n' hn' rfl rfl

/-- The Leibniz rule: $d(\beta \circ \gamma) = d\beta \circ \gamma + (-1)^p \beta \circ d\gamma$. -/
lemma compositionSection_d (U : X.C) (p q n n' : ℤ) (hn : p + q = n) (hn' : n + 1 = n')
    (β : ((sheafHomComplex X L M).obj.X p).val.obj (op U))
    (γ : ((sheafHomComplex X K L).obj.X q).val.obj (op U)) :
    ((sheafHomComplex X K M).obj.d n n').val.app (op U)
        (compositionSection X U p q n hn β γ) =
      compositionSection X U (p + 1) q n' (by lia)
          (((sheafHomComplex X L M).obj.d p (p + 1)).val.app (op U) β) γ +
        p.negOnePow • compositionSection X U p (q + 1) n' (by lia) β
          (((sheafHomComplex X K L).obj.d q (q + 1)).val.app (op U) γ) := by
  refine ((sheafHomComplex X K M).sectionsEquiv U n').injective ?_
  rw [(sheafHomComplex X K M).sectionsEquiv_d, compositionSection_cochain,
    compositionCochain_δ X U p q n n' hn hn' β γ, map_add, compositionSection_cochain]
  simp only [Units.smul_def]
  rw [map_zsmul, compositionSection_cochain]

/-- The composition $\mathcal Hom^p(L, M) \otimes \mathcal Hom^q(K, L) \to \mathcal Hom^n(K, M)$, on
the tensor product of presheaves. -/
noncomputable def compositionTensorMap (p q n : ℤ) (hn : p + q = n) :
    (underlyingPresheafComplex X (sheafHomComplex X L M).obj).X p ⊗
        (underlyingPresheafComplex X (sheafHomComplex X K L).obj).X q ⟶
      (underlyingPresheafComplex X (sheafHomComplex X K M).obj).X n where
  app U := ModuleCat.MonoidalCategory.tensorLift
    (fun β γ ↦ compositionSection X U.unop p q n hn β γ)
    (fun β β' γ ↦ compositionSection_add_left X U.unop p q n hn β β' γ)
    (fun c β γ ↦ compositionSection_smul_left X U.unop p q n hn c β γ)
    (fun β γ γ' ↦ compositionSection_add_right X U.unop p q n hn β γ γ')
    (fun c β γ ↦ compositionSection_smul_right X U.unop p q n hn c β γ)
  naturality {U V} f := ModuleCat.MonoidalCategory.tensor_ext fun β γ ↦
    (compositionSection_restrict X U.unop V.unop f.unop p q n hn β γ).symm

/-- The map `compositionTensorMap` sends $\beta \otimes \gamma$ to $\beta \circ \gamma$. -/
lemma compositionTensorMap_tmul (p q n : ℤ) (hn : p + q = n) (U : X.Cᵒᵖ)
    (β : ((underlyingPresheafComplex X (sheafHomComplex X L M).obj).X p).obj U)
    (γ : ((underlyingPresheafComplex X (sheafHomComplex X K L).obj).X q).obj U) :
    (compositionTensorMap X p q n hn).app U
        (β ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj U] γ) =
      compositionSection X U.unop p q n hn β γ := rfl

end Sections

section Morphism

variable
  (K L M : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)

/-- The total complex of the tensor product of presheaves of $\mathcal Hom^\bullet(L, M)$ and
$\mathcal Hom^\bullet(K, L)$. It is an abbreviation, so that the lemmas on total complexes apply. -/
noncomputable abbrev compositionPresheafSource :
    CochainComplex (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) ℤ :=
  tensorTotalPresheaf X (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj

/-- The composition in degree $n$, on the total complex of presheaves. -/
noncomputable def compositionPresheafDegree (n : ℤ) :
    (compositionPresheafSource X K L M).X n ⟶
      (underlyingPresheafComplex X (sheafHomComplex X K M).obj).X n :=
  HomologicalComplex.mapBifunctorDesc fun p q h ↦ compositionTensorMap X p q n (by simpa using h)

/-- On the summand of degree $(p, q)$, `compositionPresheafDegree` is `compositionTensorMap`. -/
lemma ι_compositionPresheafDegree (p q n : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n) :
    HomologicalComplex.ιMapBifunctor
          (underlyingPresheafComplex X (sheafHomComplex X L M).obj)
          (underlyingPresheafComplex X (sheafHomComplex X K L).obj)
          (curriedTensor (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj))
          (ComplexShape.up ℤ) p q n h ≫
        compositionPresheafDegree X K L M n =
      compositionTensorMap X p q n (by simpa using h) :=
  HomologicalComplex.ι_mapBifunctorDesc _ p q h

/-- The composition, as a morphism from the total complex of presheaves. -/
noncomputable def compositionPresheafMap :
    compositionPresheafSource X K L M ⟶
      underlyingPresheafComplex X (sheafHomComplex X K M).obj where
  f n := compositionPresheafDegree X K L M n
  comm' n n' hnn := by
    obtain rfl : n + 1 = n' := hnn
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ ?_
    have hpq' : p + q = n := by simpa using hpq
    rw [← Category.assoc, ι_compositionPresheafDegree, ← Category.assoc,
      HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
      HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
      HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (ComplexShape.up_mk p (p + 1) rfl) q (n + 1)
        (show p + 1 + q = n + 1 by lia),
      HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ p (ComplexShape.up_mk q (q + 1) rfl) (n + 1)
        (show p + (q + 1) = n + 1 by lia),
      Preadditive.add_comp, Linear.units_smul_comp, Linear.units_smul_comp, Category.assoc,
      Category.assoc, ι_compositionPresheafDegree, ι_compositionPresheafDegree]
    have hε₁ : ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (p, q) = 1 := rfl
    have hε₂ : ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (p, q) = p.negOnePow := rfl
    rw [hε₁, hε₂, one_smul]
    refine PresheafOfModules.hom_ext fun U ↦ ?_
    refine ModuleCat.MonoidalCategory.tensor_ext fun β γ ↦ ?_
    simp only [PresheafOfModules.comp_app, PresheafOfModules.add_app, Units.smul_def,
      PresheafOfModules.zsmul_app]
    exact compositionSection_d X U.unop p q n (n + 1) hpq' rfl β γ

/-- The morphism `compositionPresheafMap` sends $\beta \otimes \gamma$ to $\beta \circ \gamma$. -/
lemma compositionPresheafMap_tmul (p q n : ℤ) (hn : p + q = n) (U : X.C)
    (β : ((sheafHomComplex X L M).obj.X p).val.obj (op U))
    (γ : ((sheafHomComplex X K L).obj.X q).val.obj (op U)) :
    ModuleCat.Hom.hom (((compositionPresheafMap X K L M).f n).app (op U))
        ((HomologicalComplex.ιMapBifunctor
          (underlyingPresheafComplex X (sheafHomComplex X L M).obj)
          (underlyingPresheafComplex X (sheafHomComplex X K L).obj)
          (curriedTensor (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj))
          (ComplexShape.up ℤ) p q n (by simpa using hn)).app (op U)
            (β ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op U)] γ)) =
      compositionSection X U p q n hn β γ :=
  (congrArg (fun f ↦ ModuleCat.Hom.hom (f.app (op U))
      (β ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op U)] γ))
    (ι_compositionPresheafDegree X K L M p q n (by simpa using hn))).trans
      (compositionTensorMap_tmul X p q n hn (op U) β γ)

/-- The composition $\mathrm{Tot}(\mathcal Hom^\bullet(L, M) \otimes \mathcal Hom^\bullet(K, L)) \to
\mathcal Hom^\bullet(K, M)$ [Stacks, Tag 0A91]. -/
@[stacks 0A91]
noncomputable def compositionMap :
    tensorTotal X (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj ⟶
      (sheafHomComplex X K M).obj :=
  sheafifyLift X (compositionPresheafMap X K L M)

/-- The morphism `compositionMap` sends $\beta \otimes \gamma$ to $\beta \circ \gamma$. -/
lemma compositionMap_tensorTotalSection (U : X.C) (p q : ℤ)
    (β : ((sheafHomComplex X L M).obj.X p).val.obj (op U))
    (γ : ((sheafHomComplex X K L).obj.X q).val.obj (op U)) :
    ((compositionMap X K L M).f (p + q)).val.app (op U)
        (tensorTotalSection X (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj U p q
          β γ) =
      compositionSection X U p q (p + q) rfl β γ :=
  (sheafifyLift_unit_apply X (compositionPresheafMap X K L M) (p + q) (op U) _).trans
    (compositionPresheafMap_tmul X K L M p q (p + q) rfl U β γ)

end Morphism

end AlgebraicGeometry.RingedSite

end
