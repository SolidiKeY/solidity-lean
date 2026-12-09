import Solidity.Interfaces.FrontendValidation

/-!
# The `IrChecks` conjunct of frontend validation

For every text, the four clauses of `Interfaces.FrontendValidation.IrChecks`:

* `parsesTo text root` holds only when `parse text` succeeds with that root
  (`parse_is`, `SolcValidation/IrCensusParse.lean`);
* a successful parse relexes to the printed tokens of its root and passes
  `objectWf` (`Parsed.sound`, `SolcValidation/IrParse.lean`);
* a successful function renaming `Block.ren` (`SolcValidation/IrRename.lean`)
  leaves the printed tokens unchanged (`Block.ren_toks`, proved here: the
  printer prints a call's signature name, and a renaming keeps the signature);
* `selectData` (`SolcValidation/DataLayout.lean`) returns a listed entry whose
  byte length is its recorded size.
-/
namespace Solidity.SolcValidation.IrSyntax

mutual
private theorem Expr.ren_toks {F G : List FnSig} (ρ : Ren F G) {L : List String} :
    ∀ {r : Nat} (e : Expr F L r) {e' : Expr G L r}, e.ren ρ = some e' → e.toks = e'.toks
  | _, .lit _, _, h => by simp only [Expr.ren, Option.some.injEq] at h; subst h; rfl
  | _, .var _ _, _, h => by simp only [Expr.ren, Option.some.injEq] at h; subst h; rfl
  | _, .op o args, _, h => by
      simp only [Expr.ren] at h
      split at h
      · next a ha =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Expr.toks, Args.ren_toks ρ args ha]
      · cases h
  | _, .call m args, _, h => by
      simp only [Expr.ren] at h
      split at h
      · next m' a _ ha =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Expr.toks, Args.ren_toks ρ args ha]
      · cases h

private theorem Args.ren_toks {F G : List FnSig} (ρ : Ren F G) {L : List String} :
    ∀ {k : Nat} (a : Args F L k) {a' : Args G L k}, a.ren ρ = some a' → a.toks = a'.toks
  | _, .nil, _, h => by simp only [Args.ren, Option.some.injEq] at h; subst h; rfl
  | _, .cons e rest, _, h => by
      simp only [Args.ren] at h
      split at h
      · next e' r' he hr =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Args.toks, Expr.ren_toks ρ e he, Args.ren_toks ρ rest hr]
      · cases h
end

private theorem initRen_toks {F G : List FnSig} (ρ : Ren F G) {L : List String} (xs : List String) :
    ∀ (e : Option (Expr F L xs.length)) {e' : Option (Expr G L xs.length)},
      initRen ρ e = some e' → letToks xs e = letToks xs e'
  | none, _, h => by simp only [initRen, Option.some.injEq] at h; subst h; rfl
  | some e, _, h => by
      simp only [initRen, Option.map_eq_some_iff] at h
      obtain ⟨e₁, he, rfl⟩ := h
      simp only [letToks, Expr.ren_toks ρ e he]

mutual
private theorem Stmt.ren_toks : ∀ {F G : List FnSig} (ρ : Ren F G) {c : Ctl} {L : List String}
    (s : Stmt F c L) {s' : Stmt G c L}, s.ren ρ = some s' → s.toks = s'.toks
  | _, _, ρ, _, _, .block b, _, h => by
      simp only [Stmt.ren] at h
      split at h
      · next b' hb =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Stmt.toks, Block.ren_toks ρ b hb]
      · cases h
  | _, _, ρ, _, _, .discard e, _, h => by
      simp only [Stmt.ren] at h
      split at h
      · next e' he =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Stmt.toks, Expr.ren_toks ρ e he]
      · cases h
  | _, _, ρ, _, _, .assign ts e, _, h => by
      simp only [Stmt.ren] at h
      split at h
      · next e' he =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Stmt.toks, Expr.ren_toks ρ e he]
      · cases h
  | _, _, ρ, _, _, .if_ e b, _, h => by
      simp only [Stmt.ren] at h
      split at h
      · next e' b' he hb =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Stmt.toks, Expr.ren_toks ρ e he, Block.ren_toks ρ b hb]
      · cases h
  | _, _, ρ, _, _, .switch e cs, _, h => by
      simp only [Stmt.ren] at h
      split at h
      · next e' cs' he hc =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Stmt.toks, Expr.ren_toks ρ e he, Cases.ren_toks ρ cs hc]
      · cases h
  | _, _, ρ, _, _, .switchDefault e cs b, _, h => by
      simp only [Stmt.ren] at h
      split at h
      · next e' cs' b' he hc hb =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Stmt.toks, Expr.ren_toks ρ e he, Cases.ren_toks ρ cs hc, Block.ren_toks ρ b hb]
      · cases h
  | _, _, ρ, _, _, .for_ lp, _, h => by
      simp only [Stmt.ren] at h
      split at h
      · next lp' hl =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Stmt.toks, Loop.ren_toks ρ lp hl]
      · cases h
  | _, _, _, _, _, .leave, _, h => by simp only [Stmt.ren, Option.some.injEq] at h; subst h; rfl
  | _, _, _, _, _, .break_, _, h => by simp only [Stmt.ren, Option.some.injEq] at h; subst h; rfl
  | _, _, _, _, _, .continue_, _, h => by simp only [Stmt.ren, Option.some.injEq] at h; subst h; rfl
  termination_by structural _ _ _ _ _ s => s

private theorem Cases.ren_toks : ∀ {F G : List FnSig} (ρ : Ren F G) {c : Ctl} {L : List String}
    (cs : Cases F c L) {cs' : Cases G c L}, cs.ren ρ = some cs' → cs.toks = cs'.toks
  | _, _, _, _, _, .nil, _, h => by simp only [Cases.ren, Option.some.injEq] at h; subst h; rfl
  | _, _, ρ, _, _, .cons l b rest, _, h => by
      simp only [Cases.ren] at h
      split at h
      · next b' r' hb hr =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Cases.toks, Block.ren_toks ρ b hb, Cases.ren_toks ρ rest hr]
      · cases h
  termination_by structural _ _ _ _ _ cs => cs

private theorem Loop.ren_toks : ∀ {F G : List FnSig} (ρ : Ren F G) {c : Ctl} {L : List String}
    (lp : Loop F c L) {lp' : Loop G c L}, lp.ren ρ = some lp' → lp.toks = lp'.toks
  | _, _, ρ, _, _, .stmt st rest, _, h => by
      simp only [Loop.ren] at h
      split at h
      · next st' r' hs hr =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Loop.toks, Stmt.ren_toks ρ st hs, Loop.ren_toks ρ rest hr]
      · cases h
  | _, _, ρ, _, _, .let_ xs e rest, _, h => by
      simp only [Loop.ren] at h
      split at h
      · next e' r' he hr =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Loop.toks, initRen_toks ρ xs e he, Loop.ren_toks ρ rest hr]
      · cases h
  | _, _, ρ, _, _, .run e post body, _, h => by
      simp only [Loop.ren] at h
      split at h
      · next e' p' b' he hp hb =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Loop.toks, Expr.ren_toks ρ e he, Block.ren_toks ρ post hp,
            Block.ren_toks ρ body hb]
      · cases h
  termination_by structural _ _ _ _ _ lp => lp

private theorem Items.ren_toks : ∀ {F G : List FnSig} (ρ : Ren F G) {c : Ctl} {L : List String}
    {g : Nat} (fns : List (List Tok)) (is : Items F c L g) {is' : Items G c L g},
    is.ren ρ = some is' → is.toks fns = is'.toks fns
  | _, _, _, _, _, _, _, .nil, _, h => by
      simp only [Items.ren, Option.some.injEq] at h; subst h; rfl
  | _, _, ρ, _, _, _, fns, .stmt st rest, _, h => by
      simp only [Items.ren] at h
      split at h
      · next st' r' hs hr =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Items.toks, Stmt.ren_toks ρ st hs, Items.ren_toks ρ fns rest hr]
      · cases h
  | _, _, ρ, _, _, _, fns, .let_ xs e rest, _, h => by
      simp only [Items.ren] at h
      split at h
      · next e' r' he hr =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Items.toks, initRen_toks ρ xs e he, Items.ren_toks ρ fns rest hr]
      · cases h
  | _, _, ρ, _, _, _, fns, .fn k rest, _, h => by
      simp only [Items.ren] at h
      split at h
      · next r' hr =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Items.toks, Items.ren_toks ρ fns rest hr]
      · cases h
  termination_by structural _ _ _ _ _ _ _ is => is

/-- A successful function renaming leaves the printed tokens unchanged. -/
private theorem Block.ren_toks : ∀ {F G : List FnSig} (ρ : Ren F G) {c : Ctl} {L : List String}
    (b : Block F c L) {b' : Block G c L}, b.ren ρ = some b' → b.toks = b'.toks
  | _, _, ρ, _, _, .mk ss bodies items, _, h => by
      simp only [Block.ren] at h
      split at h
      · next bs is hb hi =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Block.toks, Bodies.ren_toks (ρ.lift ss) bodies hb,
            Items.ren_toks (ρ.lift ss) _ items hi]
      · cases h
  termination_by structural _ _ _ _ _ b => b

private theorem Bodies.ren_toks : ∀ {F G : List FnSig} (ρ : Ren F G) {ss : List FnSig}
    (bs : Bodies F ss) {bs' : Bodies G ss}, bs.ren ρ = some bs' → bs.toks = bs'.toks
  | _, _, _, _, .nil, _, h => by simp only [Bodies.ren, Option.some.injEq] at h; subst h; rfl
  | _, _, ρ, _, .cons body rest, _, h => by
      simp only [Bodies.ren] at h
      split at h
      · next b' r' hb hr =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Bodies.toks, Block.ren_toks ρ body hb, Bodies.ren_toks ρ rest hr]
      · cases h
  termination_by structural _ _ _ _ bs => bs
end

end Solidity.SolcValidation.IrSyntax

namespace Solidity.Frontend.ValidatorsExercised
open Solidity.SolcValidation Solidity.SolcValidation.IrSyntax Solidity.Interfaces.FrontendValidation

/-- The `IrChecks` conjunct, for every text. -/
theorem irChecks (text : String) : IrChecks text :=
  ⟨fun root h => parse_is text root h,
   fun p _ => p.sound,
   fun _ _ _ _ ρ b _ h => Block.ren_toks ρ b h,
   fun _ _ _ selected _ => ⟨selected.member, selected.ref.bytes_length⟩⟩

end Solidity.Frontend.ValidatorsExercised
