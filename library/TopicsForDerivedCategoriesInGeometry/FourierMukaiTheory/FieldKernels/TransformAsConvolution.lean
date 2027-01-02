/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.SwapKernel

/-!
# The integral transform as a convolution

Let $f \colon X \to S$ and $g \colon Y \to S$ be quasi-compact and quasi-separated.  The projections
$S \times_S X \to X$ and $S \times_S Y \to Y$ are isomorphisms.  Under them, a complex $A$ on $X$ is
a kernel on $S \times_S X$, and its convolution $E \star A$ with a kernel $E$ on $X \times_S Y$ is
the integral transform $\Phi_E(A)$.

## Main definitions

* `DCAG.FieldKernels.pullbackBaseProd`, `DCAG.FieldKernels.pushforwardBaseProd`: the derived inverse
  image and the derived direct image along $S \times_S X \to X$.
* `DCAG.FieldKernels.fourierMukaiConvolutionNatIso`: the isomorphism $\Phi_E(A) \cong E \star A$, as
  functors of $A$ and $E$.
* `DCAG.FieldKernels.compIsoOfConvolutionAssoc`: associativity of the convolution gives the
  composition of the transforms.

## References

* [Stacks Project, Tag 0FYS](https://stacks.math.columbia.edu/tag/0FYS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward derivedTensor)
open AlgebraicGeometry CategoryTheory Limits

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

section Composition

variable {A₁ A₂ A₃ B₁ B₂ B₃ K₁ K₂ K₃ : Type*} [Category* A₁] [Category* A₂] [Category* A₃]
  [Category* B₁] [Category* B₂] [Category* B₃] [Category* K₁] [Category* K₂] [Category* K₃]
  {Φ : A₁ ⥤ K₁ ⥤ A₂} {Φ' : A₂ ⥤ K₂ ⥤ A₃} {Φ'' : A₁ ⥤ K₃ ⥤ A₃} {C : B₁ ⥤ K₁ ⥤ B₂}
  {C' : B₂ ⥤ K₂ ⥤ B₃} {C'' : B₁ ⥤ K₃ ⥤ B₃} {c : K₁ ⥤ K₂ ⥤ K₃} {I₁ : A₁ ⥤ B₁} {I₂ : A₂ ⥤ B₂}
  {J₂ : B₂ ⥤ A₂} {J₃ : B₃ ⥤ A₃}

/-- Let $\Phi(M, K) \cong J_2 C(I_1 M, K)$, $\Phi'(M, K') \cong J_3 C'(I_2 M, K')$ and
$\Phi''(M, K'') \cong J_3 C''(I_1 M, K'')$ with $I_2 J_2 \cong \mathrm{id}$.  An isomorphism
$C'(C(M, K), K') \cong C''(M, c(K, K'))$ gives
$\Phi'(\Phi(M, K), K') \cong \Phi''(M, c(K, K'))$. -/
def compIsoOfConvolutionAssoc (κ : Φ ≅ I₁ ⋙ C ⋙ (Functor.whiskeringRight _ _ _).obj J₂)
    (κ' : Φ' ≅ I₂ ⋙ C' ⋙ (Functor.whiskeringRight _ _ _).obj J₃)
    (κ'' : Φ'' ≅ I₁ ⋙ C'' ⋙ (Functor.whiskeringRight _ _ _).obj J₃) (ε : J₂ ⋙ I₂ ≅ 𝟭 B₂)
    (a : bifunctorComp₁₂ C C' ≅ bifunctorComp₂₃ C'' c) :
    bifunctorComp₁₂ Φ Φ' ≅ bifunctorComp₂₃ Φ'' c :=
  NatIso.ofComponents₃
    (fun M K K' ↦ (Φ' ⋙ (evaluation _ _).obj K').mapIso ((κ.app M).app K) ≪≫ (κ'.app _).app K' ≪≫
      J₃.mapIso ((C' ⋙ (evaluation _ _).obj K').mapIso (ε.app _)) ≪≫
        J₃.mapIso (((a.app (I₁.obj M)).app K).app K') ≪≫
          ((κ''.app M).app ((c.obj K).obj K')).symm)
    (fun m K K' ↦
      have h₁ := ((evaluation _ _).obj K).map_commSq (κ.hom.commSq m)
      have h₂ := ((evaluation _ _).obj K').map_commSq
        (((evaluation _ _).obj K).map_commSq (a.hom.commSq (I₁.map m)))
      have h₃ := ((evaluation _ _).obj ((c.obj K).obj K')).map_commSq (κ''.inv.commSq m)
      (((Φ' ⋙ (evaluation _ _).obj K').map_commSq h₁).vert_comp
        ((((evaluation _ _).obj K').map_commSq (κ'.hom.commSq _)).vert_comp
          ((J₃.map_commSq ((C' ⋙ (evaluation _ _).obj K').map_commSq (ε.hom.commSq _))).vert_comp
            ((J₃.map_commSq h₂).vert_comp h₃)))).w)
    (fun M _ _ u K' ↦
      have h₁ := (κ.app M).hom.commSq u
      have h₂ := ((evaluation _ _).obj K').map_commSq ((a.app (I₁.obj M)).hom.commSq u)
      have h₃ := (κ''.app M).inv.commSq ((c.map u).app K')
      (((Φ' ⋙ (evaluation _ _).obj K').map_commSq h₁).vert_comp
        ((((evaluation _ _).obj K').map_commSq (κ'.hom.commSq _)).vert_comp
          ((J₃.map_commSq ((C' ⋙ (evaluation _ _).obj K').map_commSq (ε.hom.commSq _))).vert_comp
            ((J₃.map_commSq h₂).vert_comp h₃)))).w)
    (fun M K _ _ u ↦
      ((Φ'.map ((κ.app M).app K).hom).commSq u |>.vert_comp
        (((κ'.app _).hom.commSq u).vert_comp
          ((J₃.map_commSq ((C'.map (ε.hom.app _)).commSq u)).vert_comp
            ((J₃.map_commSq (((a.app (I₁.obj M)).app K).hom.commSq u)).vert_comp
              ((κ''.app M).inv.commSq ((c.obj K).map u)))))).w)

end Composition

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

section BaseProd

/-- The functor $\mathbf Lq^*$ on the complexes with quasi-coherent cohomology, for the projection
$q \colon S \times_S X \to X$. -/
def pullbackBaseProd : QuasicoherentDerivedCategory X ⥤
    QuasicoherentDerivedCategory (pullback (𝟙 S) f) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ derivedPullback (pullback.snd (𝟙 S) f))
    fun A ↦ isQCohAll_derivedPullback _ A.property

/-- The functor $\mathbf Rq_*$ on the complexes with quasi-coherent cohomology, for the projection
$q \colon S \times_S X \to X$. -/
def pushforwardBaseProd : QuasicoherentDerivedCategory (pullback (𝟙 S) f) ⥤
    QuasicoherentDerivedCategory X :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ derivedPushforward (pullback.snd (𝟙 S) f))
    fun A ↦ isQuasicoherent_derivedPushforward _ A

/-- The functors $\mathbf Lq^*$ and $\mathbf Rq_*$ are inverse to each other on $X$, since $q$ is an
isomorphism. -/
def baseProdUnitIso : pullbackBaseProd f ⋙ pushforwardBaseProd f ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _
      ((Scheme.Modules.derivedUnitIso (pullback.snd (𝟙 S) f)).symm.app A.obj))
    fun u ↦ ObjectProperty.hom_ext _
      ((Scheme.Modules.derivedUnitIso (pullback.snd (𝟙 S) f)).inv.naturality u.hom)

/-- The functors $\mathbf Rq_*$ and $\mathbf Lq^*$ are inverse to each other on $S \times_S X$,
since $q$ is an isomorphism. -/
def baseProdCounitIso : pushforwardBaseProd f ⋙ pullbackBaseProd f ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _
      ((Scheme.Modules.derivedCounitIso (pullback.snd (𝟙 S) f)).app A.obj))
    fun u ↦ ObjectProperty.hom_ext _
      ((Scheme.Modules.derivedCounitIso (pullback.snd (𝟙 S) f)).hom.naturality u.hom)

end BaseProd

/-- The projection $p_{23}$ from $S \times_S X \times_S Y$ to $X \times_S Y$ is an isomorphism. -/
instance isIso_fourierMukaiPr23_id : IsIso (fourierMukaiPr23 (𝟙 S) f g) :=
  (isPullback_fourierMukaiPr12_pr23 (𝟙 S) f g).isIso_snd_of_isIso

section Span

variable {T W X' Y' : Scheme.{u}} (e : T ⟶ W) [IsIso e] {p : W ⟶ X} {q : W ⟶ Y} (p₁₂ : T ⟶ X')
  (a : X' ⟶ X) (p₁₃ : T ⟶ Y') (b : Y' ⟶ Y)

/-- Let $e \colon T \to W$ be an isomorphism with $pe = ap_{12}$ and $qe = bp_{13}$.  The functors
$A \mapsto \mathbf Rb_*\mathbf R(p_{13})_*(\mathbf Lp_{12}^*\mathbf La^*A \otimes^{\mathbf L}
\mathbf Le^*E)$ and $A \mapsto \mathbf Rq_*(\mathbf Lp^*A \otimes^{\mathbf L} E)$ are isomorphic. -/
def spanConvolutionIso (hp : e ≫ p = p₁₂ ≫ a) (hq : e ≫ q = p₁₃ ≫ b)
    (E : DerivedCategory W.Modules) :
    (derivedPullback a ⋙ derivedPullback p₁₂ ⋙
      (derivedTensor T).flip.obj ((derivedPullback e).obj E) ⋙ derivedPushforward p₁₃) ⋙
        derivedPushforward b ≅
      derivedPullback p ⋙ (derivedTensor W).flip.obj E ⋙ derivedPushforward q :=
  Functor.isoWhiskerLeft (derivedPullback a ⋙ derivedPullback p₁₂ ⋙
    (derivedTensor T).flip.obj ((derivedPullback e).obj E))
      (Scheme.Modules.derivedPushforwardFactorIso p₁₃ b _ rfl) ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.derivedPullbackFactorIso p₁₂ a _ rfl)
      ((derivedTensor T).flip.obj ((derivedPullback e).obj E) ⋙ derivedPushforward (p₁₃ ≫ b)) ≪≫
        spanPullbackIso e hp hq E

/-- The isomorphism `spanConvolutionIso` is natural in the complex and in the kernel. -/
theorem spanConvolutionIso_commSq (hp : e ≫ p = p₁₂ ≫ a) (hq : e ≫ q = p₁₃ ≫ b)
    {A B : DerivedCategory X.Modules} (m : A ⟶ B) {E F : DerivedCategory W.Modules} (u : E ⟶ F) :
    CommSq ((derivedPushforward b).map
      ((derivedPushforward p₁₃).map (dtenMap ((derivedPullback p₁₂).map ((derivedPullback a).map m))
      ((derivedPullback e).map u)))) ((spanConvolutionIso e p₁₂ a p₁₃ b hp hq E).hom.app A)
      ((spanConvolutionIso e p₁₂ a p₁₃ b hp hq F).hom.app B)
      ((derivedPushforward q).map (dtenMap ((derivedPullback p).map m) u)) := by
  have h₁ := (Scheme.Modules.derivedPushforwardFactorIso p₁₃ b _ rfl).hom.commSq
    (dtenMap ((derivedPullback p₁₂).map ((derivedPullback a).map m)) ((derivedPullback e).map u))
  have h₂ := (derivedPushforward (p₁₃ ≫ b)).map_commSq (dtenMap_commSq_left
    ((Scheme.Modules.derivedPullbackFactorIso p₁₂ a _ rfl).hom.commSq m)
      ((derivedPullback e).map u))
  exact h₁.vert_comp (h₂.vert_comp (spanPullbackIso_commSq e hp hq m u))

end Span

/-- The functor $A \mapsto \mathbf Rq'_*(E \star \mathbf Lq^*A)$ for $q \colon S \times_S X \to X$
and $q' \colon S \times_S Y \to Y$. -/
abbrev baseProdConvolution (E : DerivedCategory (pullback f g).Modules) :
    DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules :=
  (derivedPullback (pullback.snd (𝟙 S) f) ⋙ derivedPullback (fourierMukaiPr12 (𝟙 S) f g) ⋙
    (derivedTensor _).flip.obj ((derivedPullback (fourierMukaiPr23 (𝟙 S) f g)).obj E) ⋙
      derivedPushforward (fourierMukaiPr13 (𝟙 S) f g)) ⋙
      derivedPushforward (pullback.snd (𝟙 S) g)

/-- There is an isomorphism $\mathbf Rq'_*(E \star \mathbf Lq^*A) \cong \Phi_E(A)$: the projections
$p_{12}$ and $p_{13}$ from $S \times_S X \times_S Y$ are those from $X \times_S Y$, and $p_{23}$ is
the identity. -/
def convolutionBaseProdIso (E : DerivedCategory (pullback f g).Modules) :
    baseProdConvolution f g E ≅ fourierMukai f g E :=
  spanConvolutionIso (fourierMukaiPr23 (𝟙 S) f g) (fourierMukaiPr12 (𝟙 S) f g)
    (pullback.snd (𝟙 S) f) (fourierMukaiPr13 (𝟙 S) f g) (pullback.snd (𝟙 S) g)
    (fourierMukaiPr23_fst (𝟙 S) f g)
    ((fourierMukaiPr23_snd (𝟙 S) f g).trans (fourierMukaiPr13_snd (𝟙 S) f g).symm) E

/-- The components of `convolutionBaseProdIso` are those of `spanConvolutionIso`. -/
theorem convolutionBaseProdIso_hom_app (E : DerivedCategory (pullback f g).Modules)
    (A : DerivedCategory X.Modules) :
    (convolutionBaseProdIso f g E).hom.app A =
      (spanConvolutionIso (fourierMukaiPr23 (𝟙 S) f g) (fourierMukaiPr12 (𝟙 S) f g)
        (pullback.snd (𝟙 S) f) (fourierMukaiPr13 (𝟙 S) f g) (pullback.snd (𝟙 S) g)
        (fourierMukaiPr23_fst (𝟙 S) f g)
        ((fourierMukaiPr23_snd (𝟙 S) f g).trans (fourierMukaiPr13_snd (𝟙 S) f g).symm)
          E).hom.app A :=
  congrArg (fun i : baseProdConvolution f g E ≅ fourierMukai f g E ↦ i.hom.app A)
    (show convolutionBaseProdIso f g E = spanConvolutionIso (fourierMukaiPr23 (𝟙 S) f g)
      (fourierMukaiPr12 (𝟙 S) f g) (pullback.snd (𝟙 S) f) (fourierMukaiPr13 (𝟙 S) f g)
      (pullback.snd (𝟙 S) g) (fourierMukaiPr23_fst (𝟙 S) f g)
      ((fourierMukaiPr23_snd (𝟙 S) f g).trans (fourierMukaiPr13_snd (𝟙 S) f g).symm) E from rfl)

/-- The isomorphism $\mathbf Rq'_*(E \star \mathbf Lq^*A) \cong \Phi_E(A)$ is natural in $A$ and
$E$. -/
theorem convolutionBaseProdIso_commSq {A B : DerivedCategory X.Modules} (m : A ⟶ B)
    {E F : DerivedCategory (pullback f g).Modules} (u : E ⟶ F) :
    CommSq ((derivedPushforward (pullback.snd (𝟙 S) g)).map (fourierMukaiConvolutionMap (𝟙 S) f g
      ((derivedPullback (pullback.snd (𝟙 S) f)).map m) u))
        ((convolutionBaseProdIso f g E).hom.app A)
      ((convolutionBaseProdIso f g F).hom.app B) (fourierMukaiMap f g m u) :=
  have h := spanConvolutionIso_commSq (fourierMukaiPr23 (𝟙 S) f g) (fourierMukaiPr12 (𝟙 S) f g)
    (pullback.snd (𝟙 S) f) (fourierMukaiPr13 (𝟙 S) f g) (pullback.snd (𝟙 S) g)
    (fourierMukaiPr23_fst (𝟙 S) f g)
    ((fourierMukaiPr23_snd (𝟙 S) f g).trans (fourierMukaiPr13_snd (𝟙 S) f g).symm) m u
  ⟨(congrArg (_ ≫ ·) (convolutionBaseProdIso_hom_app f g F B)).trans
    (h.w.trans (congrArg (· ≫ _) (convolutionBaseProdIso_hom_app f g E A).symm))⟩

variable [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]

/-- **The integral transform is a convolution**: under the identification of $S \times_S X$ with
$X$ and of $S \times_S Y$ with $Y$, the functors $(A, E) \mapsto \Phi_E(A)$ and
$(A, E) \mapsto E \star A$ are isomorphic. -/
def fourierMukaiConvolutionNatIso : fourierMukaiBifunctor f g ≅
    pullbackBaseProd f ⋙ convolutionBifunctor (𝟙 S) f g ⋙
      (Functor.whiskeringRight _ _ _).obj (pushforwardBaseProd g) :=
  NatIso.ofComponents₂
    (fun A E ↦ ObjectProperty.isoMk _ ((convolutionBaseProdIso f g E.obj).symm.app A.obj))
    (fun m E ↦ ObjectProperty.hom_ext _
      (((convolutionBaseProdIso_commSq f g m.hom (𝟙 E.obj)).vert_inv
        (g := (convolutionBaseProdIso f g E.obj).app _)
        (h := (convolutionBaseProdIso f g E.obj).app _)).w))
    (fun A _ _ u ↦ ObjectProperty.hom_ext _ <|
      ((convolutionBaseProdIso_commSq f g (𝟙 A.obj) u.hom).vert_inv
        (g := (convolutionBaseProdIso f g _).app _)
        (h := (convolutionBaseProdIso f g _).app _)).w.trans
          (congrArg (fun t ↦ _ ≫ (derivedPushforward (pullback.snd (𝟙 S) g)).map
            (fourierMukaiConvolutionMap (𝟙 S) f g t u.hom))
              ((derivedPullback (pullback.snd (𝟙 S) f)).map_id A.obj)))

end DCAG.FieldKernels
