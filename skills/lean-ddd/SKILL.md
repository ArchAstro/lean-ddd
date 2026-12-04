---
name: lean-ddd
description: Write a lean-ddd domain model (aggregates, commands, events, rules, theorems) that also works as a generated app and as runnable scenarios. Use when writing or reviewing a model built on `import DDD`, when the ddd `lint` tool reports findings, when a model's generated app shows raw JSON, bare names or "no default context", or when writing a scenario whose rules read another aggregate's state.
---

# Writing lean-ddd models that work as an app and as scenarios

A lean-ddd model is read three ways:

1. **Lean** checks it: `decide`, `evolve`, the soundness theorem, the rules.
2. **The generated app** (ddd's "Open app") turns it into a dashboard: one tab
   per aggregate, a create form per command, a timeline of events, refusals
   named by the `Why` constructor, rules shown with their gates.
3. **Scenarios** (ddd's `run` and `audit`) send commands through
   `DDD.guardedSubmit` from an empty log and report each step.

The app and scenarios are built from the model's declarations, not from names
or guesses. Everything below is about writing those declarations so all three
work. The ddd `lint` tool checks each convention; its rule ids are in brackets.

## How the app reads the model

| Lean declaration | What the app shows |
|---|---|
| `abbrev orders := Aggregate.of Order` and its doc comment | A tab "Orders", subtitle from the doc |
| `State` structure fields and their doc comments | Detail page fields, list columns, help text |
| A field whose type is an argument-free inductive (`status : Status`) | Status badge and filter tabs on the list |
| `Cmd` constructors, named arguments, doc comments | The command list, form fields with labels and help |
| `Cmd.isStart : Cmd → Bool` | Create offers only the commands that can start a record |
| Field defaults (`currency : Currency := ⟨"USD"⟩`) | The form's starting values |
| `Evt` constructors and docs | Timeline entries |
| `Why` constructors and docs | Refusal message: "Currency mismatch: expected EUR, got USD" |
| `DDD.Rule Ctx State Cmd` definitions (`rule!`) | Rules panel; gate and override per rule |
| The rules' `Ctx` type and its fields | Settings › rules context form |
| A one-field structure (`PersonId { raw : String }`) | One text input with suggestions of values already used |

Without `Cmd.isStart` the app guesses which commands start a record: it tries
each one on a blank record with blank details, and lists those the model
refuses last, with the reason.

## Conventions

### 1. Give every identity its own type  [raw-id]

```lean
/-- A person, by the id they sign in with. -/
structure PersonId where
  raw : String
  deriving Repr, DecidableEq, BEq, Hashable, ToJson, FromJson

inductive Cmd where
  /-- Hire someone. -/
  | hire (by_ : PersonId) (who : PersonId)
```

(The `ToJson` and `FromJson` derives need `import Lean.Data.Json` and
`open Lean`.) Lean then refuses a `ReportId` where a `PersonId` belongs, and the app suggests
known people when you type. A bare `(by_ : String)` gets neither.

### 2. Name every argument and document every constructor  [unnamed-args, missing-doc]

```lean
inductive Why where
  /-- The amount is in another currency than the report. -/
  | currencyMismatch (expected : Currency) (got : Currency)
```

- Named arguments become form labels and JSON keys. `| hire PersonId PersonId`
  is encoded as an array and labelled by position.
- The doc on a `Cmd` says what it asks for; on an `Evt` what happened; on a
  `Why` why it was refused. Document each state and context field too.
- Document the aggregate: `/-- One expense report, from draft to paid. -/`
  above `abbrev reports := Aggregate.of Report`.

### 3. Give the rules' context a default  [ctx-no-default]

Every rule of an aggregate is decided against one context value (`Ctx`). The
app needs one before the first command. It starts from the first of these
that exists:

1. A model definition of that type: `def defaultCtx : Ctx := { limit := 500 }`
   (define only one).
2. `{}`, when every field of the structure has a default: `limit : Nat := 500`.
3. `Inhabited Ctx`.

Then, whatever it started from, each field typed as **another aggregate's
state** (`org : Org`) is filled from that aggregate's record: the latest, or
the one picked in Settings. A context that *is* another aggregate's state
(`Rule Org Handbook Cmd`) is linked whole.

Fields with none of these start blank (0, `""`, empty), and rules decide
against the blanks until someone edits Settings: lint warns. A context with
nothing to start from at all (not a structure, no default) is an error.

### 4. Read other aggregates only through the context

A rule on reports that needs the org's people reads `ctx.org.people`, with
`org : Org` in `Ctx`. It does not take a `List PersonId` copied out of the org
by hand. Typing the field as the other aggregate's state is what lets the app and
scenarios over records connect the two.

```lean
structure Ctx where
  /-- The company the report is filed in. -/
  org : Org
  /-- Today, as days since the epoch. -/
  today : Nat := 0

/-- Only people the org employs can act on a report. -/
def worksHere : Rule Ctx Report Cmd :=
  rule! "works-here" product cite "Handbook §1"
    require (fun ctx _ c => ctx.org.people.contains c.actor)
    else deny reviewed_by ["product"]
```

(`c.actor` stands for your own `Cmd → PersonId`. `deny` maps to
`OverrideClass.never`; `deny_unless_administrator` and `deny_unless_counsel`
allow an override; `warn` only records a finding. An `informational` rule
gates nothing.)

### 5. Say which commands can start a record  [no-start]

Some commands can bring a record into being (`found`, `start`, an order's
first `addLine`); the rest need one that exists (`hire`, `submit`). Say which
in the command's namespace, next to `Cmd`:

```lean
/-- Starting a report; every other command needs one that exists. -/
def Cmd.isStart : Cmd → Bool
  | .start .. => true
  | _ => false
```

- Create offers only the commands it marks true, and names the others.
- A record offers every command: a start command can also continue a record
  (adding a second line). One the record refuses with blank details (founding
  an org that exists) is set apart, with the model's reason.
- Decide by constructor alone, as `Cmd → Bool`. `| .add n => n == 0` cannot
  be read per constructor; the app guesses instead and lint says why.
- When any command can start a record (a ledger whose `init` is a valid
  empty state), return `true` for all.
- Make `decide` agree. Refuse non-start commands on `init` and start commands
  on an existing record, for example `if r.id.isNone ∧ c.isStart = false then
  .error .notStarted`. A theorem can state it,
  `∀ c, c.isStart = false → (reports.decide reports.init c).isOk = false`,
  proved by cases on `c`.

### 6. Keep a status in the state  [no-status, info]

If records move through stages, add `status : Status` with an argument-free
`inductive Status | draft | submitted | approved | paid`, set by `evolve`.
The list page gets tabs and badges from it.

### 7. Use structures, not tuples or opaque types  [tuple, opaque-type]

- `List (String × ReportId)` shows as raw JSON with no column names. Write a
  structure and use `List Claim`:

  ```lean
  structure Claim where
    txn : String
    report : ReportId
    deriving ToJson, FromJson
  ```
- Functions and types with parameters or indices are also edited as raw JSON.
- Derive `ToJson` and `FromJson`; don't write them by hand. The app builds
  forms in the derived encoding, so a hand-written instance refuses what the
  form sends.
- Plain structures, inductives, `List`, `Array`, `Option`, `String`, `Nat`,
  `Int`, `Bool` and `Float` all get real form controls.

### 8. Make the aggregate's types serializable  [aggregate-left-out, error]

The app leaves an aggregate out when its `State`, `Cmd`, `Evt`, `Why` or `Ctx`
cannot derive `ToJson` and `FromJson`. That is usually because of a type
parameter, a function field or a dependent type. Keep those types plain and
add `deriving ToJson, FromJson`.

### 9. Money

Write money as `{cents : Nat, currency : Currency}` (also accepted: `minor`,
`amountCents`, `minorUnits`) when amounts are in minor units, and the app
formats them as currency. Any other two-field `{amount, currency}` shows as
"1,800 USD".

## Scenarios

A scenario runs commands through `DDD.guardedSubmit` from empty logs. It acts on
one record of one aggregate, or on several named records.

**Several records** (use this whenever a rule reads another aggregate):

```json
{ "mode": "live",
  "records": [
    { "name": "acme", "aggregate": "orgs" },
    { "name": "r1",   "aggregate": "reports" },
    { "name": "r2",   "aggregate": "reports", "links": { "org": "acme" } } ],
  "steps": [
    { "record": "acme", "cmd": ".found ⟨\"ana\"⟩ \"Ana\"" },
    { "record": "acme", "cmd": ".hire ⟨\"ana\"⟩ ⟨\"ben\"⟩ \"Ben\"" },
    { "record": "r1",   "cmd": ".start ⟨\"r-1\"⟩ ⟨\"ben\"⟩ ⟨\"USD\"⟩" },
    { "record": "r2",   "cmd": ".start ⟨\"r-2\"⟩ ⟨\"zed\"⟩ ⟨\"USD\"⟩", "override": "administrator" } ] }
```

- A record's rules default to every rule over its aggregate, as the app
  applies them. Give `rules` (a Lean term) to narrow them.
- Its context is built as the app builds it (convention 3): the record's
  `ctx` term if given, else the model's default; then each field typed as
  another record's state is that record's state at the time of the step. With
  several records of that type, the one a step changed last; `links` names
  one instead.
- The app's Logs › "Save as scenario" writes what someone did in the app in
  this form, so a walkthrough replays in Lean.

**One record**, the original form:

```json
{ "aggregate": "reports", "rules": "[worksHere]", "ctx": "defaultCtx",
  "mode": "live", "steps": [ { "cmd": ".start ⟨\"r-1\"⟩ ⟨\"ben\"⟩ ⟨\"USD\"⟩" } ] }
```

Here `rules` defaults to `[]` and `ctx` is a Lean term you write; nothing is
linked.

- Steps are Lean terms of the command type. Named arguments work:
  `.start (id := ⟨"r-1"⟩) (by_ := ⟨"ben"⟩) (currency := ⟨"USD"⟩)`.
- `override` names the class a step claims (`administrator`, `counsel`); a
  `deny` rule refuses it anyway.
- A refusal names the same `Why` constructor in a scenario as in the app.

## Checking a model

1. `check`: Lean elaborates every module. Fix errors and `sorry`s first.
2. `lint`: the conventions above. `ok` is false while any finding is an error.
   Each finding has `rule`, `severity`, `where` (the Lean declaration),
   `message` and `fix`. Fix errors, then warnings. Info findings are
   suggestions.
3. `run` a scenario per rule: one step that passes it, one that the rule
   refuses. Use records when the rule reads another aggregate.
4. Open the app and walk one record from create to its final status.

| Rule | Severity | What breaks |
|---|---|---|
| `aggregate-left-out` | error | The app has no tab for the aggregate |
| `ctx-no-default` | error | The context has nothing to start from: no command can be decided |
| `ctx-no-default` | warning | Some context fields start blank |
| `missing-doc` | warning | Forms, timelines and refusals show bare names |
| `unnamed-args` | warning | Forms label arguments by position |
| `tuple` | warning | Raw JSON with no column names |
| `opaque-type` | warning | The field is edited as raw JSON |
| `raw-id` | info | Free text: no suggestions, no type safety |
| `no-status` | info | The list page has nothing to filter by |
| `app-note` | warning | Something else the app left out; the message says what |

Types in the `DDD`, `Lean` and `Std` namespaces, and Lean's core types such
as `Char`, are not linted. A field without a doc comment is fine when its
type has one; the app shows the type's doc.
