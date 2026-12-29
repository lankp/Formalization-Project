/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSiteOfPresheaf/CompositionLaw.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSitePresheaf
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteOfPresheaf.Coercions
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteOfPresheaf.TransitionNaturality

/-!
# The composition law of the restriction map at the charts of the members

`.memberTransitionEtaleForm_comp`, the composition law with the morphisms of charts of `X`
carried as variables; its three hypotheses at a consumer's data
(`.memberDatumRestrict_comp_apply`, `.heq_memberChartSpaceHom_postcomp`,
`.heq_memberTransitionHom_postcomp`); the composition law `.memberDatumAb_comp_apply` in the
spelling with no restriction of scalars, and `.memberDatumAb_comp_apply'`, the same law retyped
onto the sections of the presheaf of abelian groups.

The overview and the implementation notes are in the module docstring of
`DescentAndAlgebraicSpaces/QuasiCoherent/MemberSiteOfPresheaf/Coercions.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

section CoverDense

/-! ### The composition law at the charts of the members -/

/-- **The composition law of the restriction map of the presheaf attached to a descent datum,
with the three morphisms of charts of `X` carried as variables.**  This is
`.transitionEtaleForm_base_comp` at the test spaces `chartSpace (Yi j) V'` and
`chartSpace (Yi k) V''`, the legs `memberChartMap`, the connecting morphism of charts
`.memberChartSpaceHom` and the chart `.chartSpaceIdChart`.

The three identity-and-composite morphisms of charts `idq`, `idr` and `ba` are **variables**
identified with `𝟙`, `𝟙` and `b ≫ a` by hypotheses, and the two connecting morphisms `cc` and
`e` are variables too: a consumer instantiates them with its own spellings — the ones a morphism
of the site of the charts of the members carries — and the four identifications of the
implementation notes are discharged one at a time, each in its own declaration, where each is
cheap.  Instantiating with `idq`, `idr`, `ba` *written out* instead costs four times as much to
elaborate, and the whole instantiation then exceeds the heartbeat budget.

The two test spaces are pinned by `(T := …)` and `(T' := …)` in the **`Yi`-spelling**.  They
would otherwise be inferred from `chartMap X b` in the spelling
`chartSpace X ((smallEtalePostcomp (f k) (hf k)).obj V'')`, which is the same algebraic space on
the nose and which makes **every** later identification of charts pay for that identification as
well: the instantiation times out at `isDefEq` without the pinning and takes under two
seconds with it. -/
theorem memberTransitionEtaleForm_comp (D : DescentDatum B S hS Yi f) {i j k : I}
    (V : SmallEtale B S hS (Yi i).1) (V' : SmallEtale B S hS (Yi j).1)
    (V'' : SmallEtale B S hS (Yi k).1)
    (a : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V)
    (b : (smallEtalePostcomp B S hS (f k) (hf k)).obj V'' ⟶
      (smallEtalePostcomp B S hS (f j) (hf j)).obj V')
    (idq : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f j) (hf j)).obj V') (hidq : idq = (𝟙 ((smallEtalePostcomp B S hS
        (f j) (hf j)).obj V')))
    (idr : (smallEtalePostcomp B S hS (f k) (hf k)).obj V'' ⟶
      (smallEtalePostcomp B S hS (f k) (hf k)).obj V'') (hidr : idr = (𝟙 ((smallEtalePostcomp B S hS
        (f k) (hf k)).obj V'')))
    (ba : (smallEtalePostcomp B S hS (f k) (hf k)).obj V'' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V) (hba : ba = b ≫ a)
    (cc : (smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V V'' ba)
      (isEtale_memberChartMap B S hS Yi f hf V V'' ba)).obj (chartSpaceIdChart B S hS (Yi k) V'') ⟶
      (smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V V' a) (isEtale_memberChartMap B S
        hS Yi f hf V V' a)).obj (chartSpaceIdChart B S hS (Yi j) V'))
    (hcc : HEq cc ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V V' a)
      (isEtale_memberChartMap B S hS Yi f hf V V' a)).map (memberChartSpaceHom B S hS Yi f hf V' V''
      b)))
    (e : (smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V' V'' b) (isEtale_memberChartMap
      B S hS Yi f hf V' V'' b)).obj (chartSpaceIdChart B S hS (Yi k) V'') ⟶
      (smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V' V' idq) (isEtale_memberChartMap B
        S hS Yi f hf V' V' idq)).obj (chartSpaceIdChart B S hS (Yi j) V'))
    (he : HEq e ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V' V' idq)
      (isEtale_memberChartMap B S hS Yi f hf V' V' idq)).map (memberChartSpaceHom B S hS Yi f hf V'
      V'' b)))
    (W : SmallEtale B S hS (Yi i).1)
    (eg : ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V V' a)
      (isEtale_memberChartMap B S hS Yi f hf V V' a)).obj
      (chartSpaceIdChart B S hS (Yi j) V')) ⟶ W)
    (eba : ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V V'' ba)
      (isEtale_memberChartMap B S hS Yi f hf V V'' ba)).obj
      (chartSpaceIdChart B S hS (Yi k) V'')) ⟶ W)
    (m : (D.F i).val.obj (Opposite.op W))
    (ht : (ModuleCat.Hom.hom ((D.F i).val.map eba.op) m) = (D.F i).val.map cc.op (ModuleCat.Hom.hom
      ((D.F i).val.map eg.op) m)) :
    (transitionEtaleForm B S hS Yi f D j k (memberChartPair B S hS Yi f hf V' V'' b)
          (memberChartMap B S hS Yi f hf V' V'' b)
          (memberChartMap B S hS Yi f hf V'' V'' idr)
          (isEtale_memberChartMap B S hS Yi f hf V' V'' b)
          (isEtale_memberChartMap B S hS Yi f hf V'' V'' idr)
          (memberChartPair_fst B S hS Yi f hf V' V'' b)
          (memberChartPair_snd' B S hS Yi f hf V' V'' b idr hidr)).val.app (Opposite.op
            (chartSpaceIdChart B S hS (Yi k) V''))
        (ModuleCat.Hom.hom ((D.F j).val.map e.op)
          ((transitionEtaleForm B S hS Yi f D i j (memberChartPair B S hS Yi f hf V V' a)
          (memberChartMap B S hS Yi f hf V V' a)
          (memberChartMap B S hS Yi f hf V' V' idq)
          (isEtale_memberChartMap B S hS Yi f hf V V' a)
          (isEtale_memberChartMap B S hS Yi f hf V' V' idq)
          (memberChartPair_fst B S hS Yi f hf V V' a)
          (memberChartPair_snd' B S hS Yi f hf V V' a idq hidq)).val.app (Opposite.op
            (chartSpaceIdChart B S hS (Yi j) V')) (ModuleCat.Hom.hom ((D.F i).val.map eg.op) m))) =
      (transitionEtaleForm B S hS Yi f D i k (memberChartPair B S hS Yi f hf V V'' ba)
          (memberChartMap B S hS Yi f hf V V'' ba)
          (memberChartMap B S hS Yi f hf V'' V'' idr)
          (isEtale_memberChartMap B S hS Yi f hf V V'' ba)
          (isEtale_memberChartMap B S hS Yi f hf V'' V'' idr)
          (memberChartPair_fst B S hS Yi f hf V V'' ba)
          (memberChartPair_snd' B S hS Yi f hf V V'' ba idr hidr)).val.app (Opposite.op
            (chartSpaceIdChart B S hS (Yi k) V'')) (ModuleCat.Hom.hom ((D.F i).val.map eba.op) m) :=
            by
  refine transitionEtaleForm_base_comp B S hS Yi f (T := chartSpace B S hS (Yi j) V')
    (T' := chartSpace B S hS (Yi k) V'') D (chartMap B S hS X b) (isEtale_chartMap B S hS X b) i j k
    (memberChartPair B S hS Yi f hf V V' a) (memberChartMap B S hS Yi f hf V V' a) (memberChartMap B
      S hS Yi f hf V' V' idq)
    (isEtale_memberChartMap B S hS Yi f hf V V' a) (isEtale_memberChartMap B S hS Yi f hf V' V' idq)
    (memberChartMap B S hS Yi f hf V V'' ba) (memberChartMap B S hS Yi f hf V' V'' b)
      (memberChartMap B S hS Yi f hf V'' V'' idr)
    (isEtale_memberChartMap B S hS Yi f hf V V'' ba) (isEtale_memberChartMap B S hS Yi f hf V' V''
      b) (isEtale_memberChartMap B S hS Yi f hf V'' V'' idr)
    ?_ ?_
    (memberChartPair_fst B S hS Yi f hf V V' a) (memberChartPair_snd' B S hS Yi f hf V V' a idq
      hidq)
    ?_ ?_
    (memberChartPair B S hS Yi f hf V' V'' b) (memberChartPair B S hS Yi f hf V V'' ba)
    (memberChartPair_fst B S hS Yi f hf V' V'' b) (memberChartPair_snd' B S hS Yi f hf V' V'' b idr
      hidr)
    (memberChartPair_fst B S hS Yi f hf V V'' ba) (memberChartPair_snd' B S hS Yi f hf V V'' ba idr
      hidr)
    (chartSpaceIdChart B S hS (Yi k) V'') (chartSpaceIdChart B S hS (Yi j) V') (memberChartSpaceHom
      B S hS Yi f hf V' V'' b)
    (ModuleCat.Hom.hom ((D.F i).val.map eg.op) m) (ModuleCat.Hom.hom ((D.F i).val.map eba.op) m)
    cc hcc ht e he
  all_goals subst hba hidq
  · rfl
  · rfl
  · exact (Category.assoc _ _ _).trans (congrArg _ (memberChartPair_fst B S hS Yi f hf V V' a))
  · exact (Category.assoc _ _ _).trans
      (congrArg _ (memberChartPair_snd' B S hS Yi f hf V V' a _ rfl))

/-- **The connecting restriction of charts of the source member, read at the chart the composite
morphism of the site induces.**  The two spellings are the same morphism on the nose; the content
is that the identification is performed **here**, in a declaration of its own, so that
`.memberTransitionEtaleForm_comp` is instantiated with no identification left to make. -/
theorem heq_memberChartSpaceHom_postcomp
    (p q r : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q) (h : q ⟶ r) : HEq
    (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS
      Yi f hf g.unop))
        (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf
          g.unop))).map (memberChartSpaceHom B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f
          hf h.unop))) :
      (smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 r.unop.2 (memberHom B S hS
        Yi f hf (g ≫ h).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 r.unop.2 (memberHom B
        S hS Yi f hf (g ≫ h).unop))).obj (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2) ⟶
      (smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS
        Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS
        Yi f hf g.unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))
    ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS
      Yi f hf g.unop))
        (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf
          g.unop))).map (memberChartSpaceHom B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f
          hf h.unop))) := HEq.rfl

/-- **The morphism of charts of the target member a morphism of the site induces is
`.memberChartSpaceHom` pushed forward along the self leg, read at the chart over which the
transition reads its target.**  This is `.memberChartSpaceHom_postcomp` with both sides retyped,
and like `.heq_memberChartSpaceHom_postcomp` its content is that the retyping happens in a
declaration of its own. -/
theorem heq_memberTransitionHom_postcomp
    (q r : (MemberSite B S hS Yi f hf)ᵒᵖ) (h : q ⟶ r) : HEq
    ((memberTransitionHom B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f hf h.unop)) :
      ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS
      Yi f hf h.unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi
      f hf h.unop))).obj (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2)) ⟶ ((smallEtalePostcomp B
      S hS (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS Yi f hf (𝟙 q).unop))
      (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS Yi f hf (𝟙
      q).unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)))
    ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS
      Yi f hf (𝟙 q).unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S
      hS Yi f hf (𝟙 q).unop))).map (memberChartSpaceHom B S hS Yi f hf q.unop.2 r.unop.2 (memberHom
      B S hS Yi f hf h.unop))) := HEq.rfl

end CoverDense

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
