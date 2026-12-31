/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageAlgebraMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackId

/-!
# Morphisms of direct image algebras on an algebraic space

A morphism $f \colon Y \to Z$ over an algebraic space $X$, with structure morphisms $y$ and $z$,
induces a morphism of $\mathcal O_X$-algebras $z_*\mathcal O_Z \to y_*\mathcal O_Y$. It is
compatible with composition and identities.

## Main definitions

* `AlgebraicGeometry.Space.pushforwardAlgebraMap`: the morphism of algebras.

## Main results

* `AlgebraicGeometry.Space.pushforwardAlgebraMap_comp`: its compatibility with composition.
* `AlgebraicGeometry.Space.pushforwardAlgebraMap_id`: its compatibility with identities.
* `AlgebraicGeometry.Space.isIso_fSharp_id`: the structure map $\mathcal O_A \to
  (\mathrm{id}_A)_*\mathcal O_A$ is an isomorphism.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If $c' \circ c = \mathrm{id}$, then $(b' \circ c') \circ (c \circ w) = b' \circ w$. -/
theorem cancelRetractionLeft {D : Type*} [Category D] {P T V R : D} (w : P ⟶ T)
    {c : T ⟶ V} {c' : V ⟶ T} (hc : c ≫ c' = 𝟙 T) (b' : T ⟶ R) :
    (w ≫ c) ≫ (c' ≫ b') = w ≫ b' := by
  rw [Category.assoc, ← Category.assoc c c' b', hc, Category.id_comp]

/-- A composite of four morphisms, regrouped. -/
private theorem comp_assoc₄ {D : Type*} [Category D] {P Q R T V : D} (a : P ⟶ Q) (b : Q ⟶ R)
    (c : R ⟶ T) (d : T ⟶ V) : a ≫ b ≫ c ≫ d = (a ≫ b ≫ c) ≫ d := by
  rw [Category.assoc, Category.assoc]

/-! ### The structure map of a composite -/

section CompositionLaw

variable {X X₁ X₂ : AlgebraicSpaces B S hS}

/-- For equal morphisms $q = q'$ of algebraic spaces, the structure map of $q$ followed by the
identification of the direct images is the structure map of $q'$. -/
theorem pushforwardCommRingFunctor_fSharp_comp_eqToHom {q q' : X₁ ⟶ X} (h : q = q') :
    (smallEtaleRingedToposHom B S hS q).fSharp ≫
        eqToHom (congrArg
          (fun r : X₁ ⟶ X ↦
            (pushforwardCommRingFunctor
              (smallEtaleRingedToposHom B S hS r).toToposHom).obj
                (smallEtaleRingedTopos B S hS X₁).O) h) =
      (smallEtaleRingedToposHom B S hS q').fSharp := by
  subst h
  exact Category.comp_id _

/-- For morphisms $a$ and $b$ of algebraic spaces, the composite of the structure map of $b$ with
the direct image of that of $a$ is the structure map of $b \circ a$, also after a further morphism
$t$ ([Stacks, Tag 03G8]). -/
theorem fSharp_comp_compRingIso (a : X₁ ⟶ X₂) (b : X₂ ⟶ X)
    {T : Sheaf (SmallEtale.topology B S hS X.1) CommRingCat.{u}}
    (t : (pushforwardCommRingFunctor
            (smallEtaleRingedToposHom B S hS (a ≫ b)).toToposHom).obj
          (smallEtaleRingedTopos B S hS X₁).O ⟶ T) :
    (smallEtaleRingedToposHom B S hS b).fSharp ≫
        ((pushforwardCommRingFunctor
              (smallEtaleRingedToposHom B S hS b).toToposHom).map
            (smallEtaleRingedToposHom B S hS a).fSharp ≫
          (pushforwardCommRingCompIso (smallEtaleRingedToposHom B S hS a).toToposHom
              (smallEtaleRingedToposHom B S hS b).toToposHom
              (smallEtaleRingedTopos B S hS X₁).O).hom ≫
            (smallEtaleRingedToposHomCompRingIso B S hS a b).hom.app
              (smallEtaleRingedTopos B S hS X₁).O ≫ t) =
      (smallEtaleRingedToposHom B S hS (a ≫ b)).fSharp ≫ t := by
  refine Eq.trans ?_ (congrArg (· ≫ t) (smallEtaleRingedToposHom_comp_fSharp B S hS a b))
  simp only [RingedToposHom.comp, Category.assoc]

end CompositionLaw

/-! ### The map of direct images -/

section Functoriality

variable {A₁ A₂ A₃ X : AlgebraicSpaces B S hS}

/-- For morphisms $a \colon A_1 \to A_2$ and $y \colon A_2 \to X$, the map $y_*\mathcal O_{A_2} \to
(y \circ a)_*\mathcal O_{A_1}$ of sheaves of sets. -/
noncomputable def pushforwardSetMap (a : A₁ ⟶ A₂) (y : A₂ ⟶ X) :
    (smallToposMorphismTypeU B S hS y).pushforward.obj (structureSetSheaf B S hS A₂) ⟶
      (smallToposMorphismTypeU B S hS (a ≫ y)).pushforward.obj
        (structureSetSheaf B S hS A₁) :=
  (smallToposMorphismTypeU B S hS y).pushforward.map (structureSharpSet B S hS a) ≫
    (smallToposMorphismTypeUComp B S hS a y).hom.app (structureSetSheaf B S hS A₁)

/-- The maps $y_*\mathcal O_{A_2} \to (y \circ a)_*\mathcal O_{A_1}$ of sheaves of sets are
compatible with composition. -/
theorem pushforwardSetMap_comp (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃) (y : A₃ ⟶ X) :
    pushforwardSetMap B S hS b y ≫ pushforwardSetMap B S hS a (b ≫ y) =
      pushforwardSetMap B S hS (a ≫ b) y := by
  have hnat := (smallToposMorphismTypeUComp B S hS b y).hom.naturality
    (structureSharpSet B S hS a)
  have hcoc := smallToposMorphismTypeU_comp_assoc B S hS a b y (structureSetSheaf B S hS A₁)
  simp only [pushforwardSetMap]
  calc _ = _ := Category.assoc _ _ _
    _ = _ := congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
    _ = _ := congrArg (_ ≫ · ≫ _) hnat.symm
    _ = _ := congrArg (_ ≫ ·) (Category.assoc _ _ _)
    _ = _ := congrArg (_ ≫ _ ≫ ·) hcoc.symm
    _ = _ := congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
    _ = _ := congrArg (_ ≫ · ≫ _) (Functor.map_comp (smallToposMorphismTypeU B S hS y).pushforward
        ((smallEtaleDirectImage B S hS b).map (structureSharpSet B S hS a))
        ((smallToposMorphismTypeUComp B S hS a b).hom.app (structureSetSheaf B S hS A₁))).symm
    _ = _ := (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ _)
        (Functor.map_comp (smallToposMorphismTypeU B S hS y).pushforward _ _).symm
    _ = _ := congrArg (· ≫ _) (congrArg _ (structureSharpSet_comp B S hS a b))

/-- For morphisms $a \colon A_1 \to A_2$ and $y \colon A_2 \to X$, the map $y_*\mathcal O_{A_2} \to
(y \circ a)_*\mathcal O_{A_1}$ of sheaves of rings. -/
noncomputable def pushforwardAlgMap (a : A₁ ⟶ A₂) (y : A₂ ⟶ X) :
    (pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS y).toToposHom).obj
        (smallEtaleRingedTopos B S hS A₂).O ⟶
      (pushforwardCommRingFunctor
        (smallEtaleRingedToposHom B S hS (a ≫ y)).toToposHom).obj
          (smallEtaleRingedTopos B S hS A₁).O :=
  (pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS y).toToposHom).map
      (smallEtaleRingedToposHom B S hS a).fSharp ≫
    (pushforwardCommRingCompIso (smallEtaleRingedToposHom B S hS a).toToposHom
        (smallEtaleRingedToposHom B S hS y).toToposHom
        (smallEtaleRingedTopos B S hS A₁).O).hom ≫
    (smallEtaleRingedToposHomCompRingIso B S hS a y).hom.app
      (smallEtaleRingedTopos B S hS A₁).O

/-- The map $y_*\mathcal O_{A_2} \to (y \circ a)_*\mathcal O_{A_1}$ of sheaves of rings is that of
sheaves of sets. -/
theorem forgetRing_pushforwardAlgMap (a : A₁ ⟶ A₂) (y : A₂ ⟶ X) :
    (smallEtaleRingedTopos B S hS X).forgetRing.map (pushforwardAlgMap B S hS a y) =
      pushforwardSetMap B S hS a y := by
  have hmap : (smallEtaleRingedTopos B S hS X).forgetRing.map
        ((pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS y).toToposHom).map
          (smallEtaleRingedToposHom B S hS a).fSharp) =
      (smallToposMorphismTypeU B S hS y).pushforward.map (structureSharpSet B S hS a) :=
    (underlyingRingSheaf_map_pullbackCommRingSheafMap (SmallEtale.topology B S hS X.1)
      (Φ := (smallEtaleRingedToposHom B S hS y).toToposHom.pushforward)
      (smallEtaleRingedToposHom B S hS a).fSharp).trans
      (congrArg (smallEtaleRingedToposHom B S hS y).toToposHom.pushforward.map
        (forgetRing_map_fSharp B S hS a))
  have hcomp := pushforwardCommRingCompIso_hom_forget (smallEtaleRingedToposHom B S hS a).toToposHom
    (smallEtaleRingedToposHom B S hS y).toToposHom (smallEtaleRingedTopos B S hS A₁).O
  have hiso := underlyingRingSheaf_map_pullbackCommRingSheafFunctorIsoOfNatIso_hom
    (SmallEtale.topology B S hS X.1) (smallEtaleRingedTopos B S hS A₁).O
    (smallToposMorphismTypeUComp B S hS a y)
  simp only [pushforwardAlgMap, pushforwardSetMap]
  refine ((smallEtaleRingedTopos B S hS X).forgetRing.map_comp _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) hmap (((smallEtaleRingedTopos B S hS X).forgetRing.map_comp _ _).trans
    (congrArg₂ (· ≫ ·) hcomp hiso))).trans ?_
  exact congrArg (_ ≫ ·)
    (Category.id_comp _)

/-- The maps $y_*\mathcal O_{A_2} \to (y \circ a)_*\mathcal O_{A_1}$ of sheaves of rings are
compatible with composition. -/
theorem pushforwardAlgMap_comp (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃) (y : A₃ ⟶ X) :
    pushforwardAlgMap B S hS b y ≫ pushforwardAlgMap B S hS a (b ≫ y) =
      pushforwardAlgMap B S hS (a ≫ b) y := by
  refine (smallEtaleRingedTopos B S hS X).forgetRing.map_injective ?_
  rw [CategoryTheory.Functor.map_comp, forgetRing_pushforwardAlgMap,
    forgetRing_pushforwardAlgMap, forgetRing_pushforwardAlgMap]
  exact pushforwardSetMap_comp B S hS a b y

/-- For equal morphisms $m = m'$, the maps $m_*\mathcal O_{A_2} \to (m \circ a)_*\mathcal O_{A_1}$
and $m'_*\mathcal O_{A_2} \to (m' \circ a)_*\mathcal O_{A_1}$ agree under the identifications. -/
theorem eqToHom_comp_pushforwardAlgMap (a : A₁ ⟶ A₂) {m m' : A₂ ⟶ X} (h : m = m') :
    eqToHom (congrArg (fun q : A₂ ⟶ X ↦
          (pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS q).toToposHom).obj
            (smallEtaleRingedTopos B S hS A₂).O) h) ≫
        pushforwardAlgMap B S hS a m' =
      pushforwardAlgMap B S hS a m ≫
        eqToHom (congrArg (fun q : A₁ ⟶ X ↦
          (pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS q).toToposHom).obj
            (smallEtaleRingedTopos B S hS A₁).O)
          (congrArg (fun k : A₂ ⟶ X ↦ a ≫ k) h)) := by
  subst h
  rw [eqToHom_refl _ _, eqToHom_refl _ _, Category.id_comp, Category.comp_id]

/-- If the structure map of $a$ is an isomorphism, so is $y_*\mathcal O_{A_2} \to (y \circ
a)_*\mathcal O_{A_1}$. -/
theorem isIso_pushforwardAlgMap (a : A₁ ⟶ A₂) (y : A₂ ⟶ X)
    (ha : IsIso (smallEtaleRingedToposHom B S hS a).fSharp) :
    IsIso (pushforwardAlgMap B S hS a y) := by
  have := ha
  have h1 : IsIso ((pushforwardCommRingFunctor
        (smallEtaleRingedToposHom B S hS y).toToposHom).map
      (smallEtaleRingedToposHom B S hS a).fSharp) := inferInstance
  have h2 : IsIso (pushforwardCommRingCompIso
      (smallEtaleRingedToposHom B S hS a).toToposHom
      (smallEtaleRingedToposHom B S hS y).toToposHom
      (smallEtaleRingedTopos B S hS A₁).O).hom :=
    Iso.isIso_hom _
  have h3 : IsIso ((smallEtaleRingedToposHomCompRingIso B S hS a y).hom.app
      (smallEtaleRingedTopos B S hS A₁).O) := inferInstance
  rw [pushforwardAlgMap]
  exact IsIso.comp_isIso' h1 (IsIso.comp_isIso' h2 h3)

end Functoriality

/-! ### The structure map of an identity -/

/-- The structure map $\mathcal O_A \to (\mathrm{id}_A)_*\mathcal O_A$ is an isomorphism. -/
@[stacks 03G8 "the identity clause: the structure map of an identity is an isomorphism"]
theorem isIso_fSharp_id (A : AlgebraicSpaces B S hS) :
    IsIso (smallEtaleRingedToposHom B S hS (𝟙 A)).fSharp := by
  suffices hs : IsIso ((smallEtaleRingedTopos B S hS A).forgetRing.map
      (smallEtaleRingedToposHom B S hS (𝟙 A)).fSharp) from
    isIso_of_reflects_iso _ (smallEtaleRingedTopos B S hS A).forgetRing
  rw [forgetRing_map_fSharp B S hS (𝟙 A), structureSharpSet_id B S hS A]
  exact ((smallEtaleDirectImageIdIso B S hS A).app (structureSetSheaf B S hS A)).isIso_inv

/-! ### Morphisms over an algebraic space -/

section Morphisms

variable {X : AlgebraicSpaces B S hS} {Y Z : Over X}

/-- For a morphism $Y \to Z$ over $X$, the map $z_*\mathcal O_Z \to y_*\mathcal O_Y$ is compatible
with the maps from $\mathcal O_X$. -/
theorem fSharp_comp_pushforwardRingMap (f : Y ⟶ Z) :
    (smallEtaleRingedToposHom B S hS Z.hom).fSharp ≫ pushforwardRingMap B S hS f =
      (smallEtaleRingedToposHom B S hS Y.hom).fSharp :=
  (fSharp_comp_compRingIso B S hS f.left Z.hom
      (eqToHom (congrArg
        (fun q : Y.left ⟶ X ↦
          (pushforwardCommRingFunctor
            (smallEtaleRingedToposHom B S hS q).toToposHom).obj
              (smallEtaleRingedTopos B S hS Y.left).O)
        (Over.w f)))).trans
    (pushforwardCommRingFunctor_fSharp_comp_eqToHom B S hS (Over.w f))

/-- A morphism of the underlying sheaves of rings which is compatible with the maps from $\mathcal
O_X$ is a morphism of algebras. -/
def AlgebraSheaf.homMk {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
    {A A' : AlgebraSheaf.{u, u} B S hS F hF} (h : A.right ⟶ A'.right) (w : A.hom ≫ h = A'.hom) :
    A ⟶ A' where
  right := h
  comm U := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app U) w)

/-- The map from $\mathcal O_X$ to the algebra $y_*\mathcal O_Y$ is the structure map of $y$. -/
theorem pushforwardAlgebra_hom (Y : Over X) :
    (pushforwardAlgebra B S hS Y).hom = (smallEtaleRingedToposHom B S hS Y.hom).fSharp :=
  rfl

/-- For a morphism $Y \to Z$ over $X$, the map $z_*\mathcal O_Z \to y_*\mathcal O_Y$ is compatible
with the algebra structures. -/
theorem pushforwardAlgebra_hom_comp_pushforwardRingMap (f : Y ⟶ Z) :
    (pushforwardAlgebra B S hS Z).hom ≫ pushforwardRingMap B S hS f =
      (pushforwardAlgebra B S hS Y).hom := by
  rw [pushforwardAlgebra_hom, pushforwardAlgebra_hom]
  exact fSharp_comp_pushforwardRingMap B S hS f

/-- The morphism of algebras $z_*\mathcal O_Z \to y_*\mathcal O_Y$ of a morphism $Y \to Z$ over $X$
([Stacks, Tag 081V]). -/
@[stacks 081V "the direct image f ↦ f_* 𝒪_Y on morphisms, as a map of 𝒪_X-algebras"]
def pushforwardAlgebraMap (f : Y ⟶ Z) :
    pushforwardAlgebra B S hS Z ⟶ pushforwardAlgebra B S hS Y :=
  AlgebraSheaf.homMk B S hS (pushforwardRingMap B S hS f)
    (pushforwardAlgebra_hom_comp_pushforwardRingMap B S hS f)

/-- The morphism of sheaves of rings which underlies `pushforwardAlgebraMap`. -/
@[simp]
theorem pushforwardAlgebraMap_right (f : Y ⟶ Z) :
    (pushforwardAlgebraMap B S hS f).right = pushforwardRingMap B S hS f :=
  rfl

/-- For a morphism $f \colon Y \to Z$ over $X$, the map $z_*\mathcal O_Z \to y_*\mathcal O_Y$ is the
map $z_*\mathcal O_Z \to (z \circ f)_*\mathcal O_Y$ under the identification $z \circ f = y$. -/
theorem pushforwardRingMap_eq (f : Y ⟶ Z) :
    pushforwardRingMap B S hS f =
      pushforwardAlgMap B S hS f.left Z.hom ≫
        eqToHom (congrArg
          (fun q : Y.left ⟶ X ↦
            (pushforwardCommRingFunctor
              (smallEtaleRingedToposHom B S hS q).toToposHom).obj
                (smallEtaleRingedTopos B S hS Y.left).O)
          (Over.w f)) :=
  comp_assoc₄
    ((pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS Z.hom).toToposHom).map
      (smallEtaleRingedToposHom B S hS f.left).fSharp)
    ((pushforwardCommRingCompIso (smallEtaleRingedToposHom B S hS f.left).toToposHom
        (smallEtaleRingedToposHom B S hS Z.hom).toToposHom
        (smallEtaleRingedTopos B S hS Y.left).O).hom)
    ((smallEtaleRingedToposHomCompRingIso B S hS f.left Z.hom).hom.app
      (smallEtaleRingedTopos B S hS Y.left).O)
    (eqToHom (congrArg
      (fun q : Y.left ⟶ X ↦
        (pushforwardCommRingFunctor
          (smallEtaleRingedToposHom B S hS q).toToposHom).obj
            (smallEtaleRingedTopos B S hS Y.left).O)
      (Over.w f)))

/-- A composite of three morphisms and three identifications, regrouped. -/
private theorem comp_eqToHom_comp_aux {D : Type*} [Category D] {N M M' L L' L'' : D}
    (a : N ⟶ M) (e : M ⟶ M') (c : M' ⟶ L) (e₂ : L ⟶ L') (c' : M ⟶ L'') (e' : L'' ⟶ L)
    (e'' : L'' ⟶ L') {m : N ⟶ L''} (h : e ≫ c = c' ≫ e') (h' : e'' = e' ≫ e₂)
    (hm : a ≫ c' = m) : m ≫ e'' = (a ≫ e) ≫ c ≫ e₂ := by
  subst h' hm
  simp [reassoc_of% h]

/-- For $a \colon A_1 \to A_2$, $b \colon A_2 \to A_3$ and $y \colon A_3 \to X$, the composition law
of `pushforwardAlgMap`, with identifications $c = b \circ a$, $y \circ b = y_2$ and
$y_2 \circ a = y_1$. -/
private theorem pushforwardAlgMap_comp_eqToHom_aux {A₁ A₂ A₃ : AlgebraicSpaces B S hS}
    (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃) {c : A₁ ⟶ A₃} (y : A₃ ⟶ X) {y₂ : A₂ ⟶ X} {y₁ : A₁ ⟶ X}
    (hc : c = a ≫ b) (h : c ≫ y = y₁) (h₂ : b ≫ y = y₂) (h₁ : a ≫ y₂ = y₁) :
    pushforwardAlgMap B S hS c y ≫ eqToHom (congrArg (fun q : A₁ ⟶ X ↦
        (pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS q).toToposHom).obj
          (smallEtaleRingedTopos B S hS A₁).O) h) =
      (pushforwardAlgMap B S hS b y ≫ eqToHom (congrArg (fun q : A₂ ⟶ X ↦
        (pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS q).toToposHom).obj
          (smallEtaleRingedTopos B S hS A₂).O) h₂)) ≫
      pushforwardAlgMap B S hS a y₂ ≫ eqToHom (congrArg (fun q : A₁ ⟶ X ↦
        (pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS q).toToposHom).obj
          (smallEtaleRingedTopos B S hS A₁).O) h₁) := by
  subst hc
  exact comp_eqToHom_comp_aux _ _ _ _ _ _ _
    (eqToHom_comp_pushforwardAlgMap B S hS a h₂) (eqToHom_trans _ _).symm
    (pushforwardAlgMap_comp B S hS a b y)

/-- The composition law of `pushforwardAlgMap` for morphisms over $X$, with the identifications of
the structure morphisms. -/
theorem pushforwardAlgMap_comp_eqToHom {Y₁ Y₂ Y₃ : Over X} (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) :
    pushforwardAlgMap B S hS (f ≫ g).left Y₃.hom ≫ eqToHom (congrArg (fun q : Y₁.left ⟶ X ↦
        (pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS q).toToposHom).obj
        (smallEtaleRingedTopos B S hS Y₁.left).O) (Over.w (f ≫ g))) =
      (pushforwardAlgMap B S hS g.left Y₃.hom ≫ eqToHom (congrArg (fun q : Y₂.left ⟶ X ↦
        (pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS q).toToposHom).obj
        (smallEtaleRingedTopos B S hS Y₂.left).O) (Over.w g))) ≫ (pushforwardAlgMap B S hS f.left
        Y₂.hom ≫ eqToHom (congrArg (fun q : Y₁.left ⟶ X ↦ (pushforwardCommRingFunctor
        (smallEtaleRingedToposHom B S hS q).toToposHom).obj (smallEtaleRingedTopos B S hS
        Y₁.left).O) (Over.w f))) :=
  pushforwardAlgMap_comp_eqToHom_aux B S hS f.left g.left Y₃.hom (Over.comp_left _ _ _ f g)
    (Over.w (f ≫ g)) (Over.w g) (Over.w f)

/-- The maps $z_*\mathcal O_Z \to y_*\mathcal O_Y$ of sheaves of rings are compatible with
composition. -/
theorem pushforwardRingMap_comp {Y₁ Y₂ Y₃ : Over X} (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) :
    pushforwardRingMap B S hS (f ≫ g) =
      pushforwardRingMap B S hS g ≫ pushforwardRingMap B S hS f :=
  (pushforwardRingMap_eq B S hS (f ≫ g)).trans
    ((pushforwardAlgMap_comp_eqToHom B S hS f g).trans
      (congrArg₂ (fun p q ↦ p ≫ q) (pushforwardRingMap_eq B S hS g)
        (pushforwardRingMap_eq B S hS f)).symm)

/-- The morphisms of algebras $z_*\mathcal O_Z \to y_*\mathcal O_Y$ are compatible with composition.
-/
theorem pushforwardAlgebraMap_comp {Y₁ Y₂ Y₃ : Over X} (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) :
    pushforwardAlgebraMap B S hS (f ≫ g) =
      pushforwardAlgebraMap B S hS g ≫ pushforwardAlgebraMap B S hS f :=
  AlgebraSheaf.Hom.ext (pushforwardRingMap_comp B S hS f g)

/-- If the structure map of a morphism $Y \to Z$ over $X$ is an isomorphism, so is $z_*\mathcal O_Z
\to y_*\mathcal O_Y$. -/
theorem isIso_pushforwardRingMap (f : Y ⟶ Z)
    (ha : IsIso (smallEtaleRingedToposHom B S hS f.left).fSharp) :
    IsIso (pushforwardRingMap B S hS f) := by
  have hm : IsIso (pushforwardAlgMap B S hS f.left Z.hom) :=
    isIso_pushforwardAlgMap B S hS f.left Z.hom ha
  rw [pushforwardRingMap_eq B S hS f]
  exact IsIso.comp_isIso' hm (inferInstance : IsIso (eqToHom (congrArg
    (fun q : Y.left ⟶ X ↦
      (pushforwardCommRingFunctor (smallEtaleRingedToposHom B S hS q).toToposHom).obj
        (smallEtaleRingedTopos B S hS Y.left).O)
    (Over.w f))))

/-- The identity of $Y$ induces the identity of the sheaf of rings $y_*\mathcal O_Y$. -/
theorem pushforwardRingMap_id (Y : Over X) :
    pushforwardRingMap B S hS (𝟙 Y) = 𝟙 (pushforwardAlgebra B S hS Y).right := by
  have : IsIso (pushforwardRingMap B S hS (𝟙 Y)) :=
    isIso_pushforwardRingMap B S hS (𝟙 Y) (isIso_fSharp_id B S hS Y.left)
  exact (cancel_mono (pushforwardRingMap B S hS (𝟙 Y))).mp
    (((pushforwardRingMap_comp B S hS (𝟙 Y) (𝟙 Y)).symm.trans
        (congrArg (fun m : Y ⟶ Y ↦ pushforwardRingMap B S hS m)
          (Category.comp_id (𝟙 Y)))).trans
      (Category.id_comp (pushforwardRingMap B S hS (𝟙 Y))).symm)

/-- The identity of $Y$ induces the identity of the algebra $y_*\mathcal O_Y$. -/
theorem pushforwardAlgebraMap_id (Y : Over X) :
    pushforwardAlgebraMap B S hS (𝟙 Y) = 𝟙 (pushforwardAlgebra B S hS Y) :=
  AlgebraSheaf.Hom.ext (pushforwardRingMap_id B S hS Y)

end Morphisms

end AlgebraicGeometry.Space
