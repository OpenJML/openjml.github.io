---
title: JML Tutorial - Reasoning about locks
---

JML does not attempt to specify concurrent programs in full, but it can describe which locks (monitors) a thread holds.

* `\lockset` is the set of objects whose locks the current thread holds. Its type is `\set<Object>`, so a specification can ask `\lockset.contains(o)` (or `\lockset[o]`) and `\lockset.isEmpty()`.
* A `synchronized (o) {...}` statement adds `o` to `\lockset` while its body executes; a `synchronized` method adds `this` (or, for a static method, the class object). When the body completes, normally or by an exception, the `\lockset` is set to its previous value again. The specification clauses of a synchronized method are evaluated outside its lock (that is, without the lock being held).
* A method call does not change the caller's `\lockset`. So `\lockset` never appears in an `assignable` clause.
* `a <# b` says that lock `a` is ordered before lock `b`; `a <#= b` means `a <# b || a == b`. `<#` is a strict partial order (irreflexive and transitive) on non-null references; any particular order must be stated in the specifications. A program that always acquires locks in this order cannot deadlock on them.
* `\max(s)` is `null` if the set `s` is empty, and the greatest element of `s` under `<#=` if it has one; otherwise its value is not specified. `\max(\lockset)` is the most recently acquired lock when locks are acquired in order.

In the following example, `update` acquires `a` and then `b`, so it requires that its caller not hold `b`. `client` violates that precondition. In `max`, the order of `a` and `b` determines `\max(\lockset)`; in `unordered` nothing does.

```Java
{% include_relative LockExample.java %}
```
OpenJML points out several problems with the above code, as shown in the following.
```
{% include_relative LockExample.out %}
```

`\lockset`, `<#` and `\max` are checked by the static checker (ESC). The runtime checker (RAC) checks `\lockset.contains(o)` and `\lockset[o]`, using `Thread.holdsLock`; other uses of `\lockset`, and `<#` and `\max`, are not checked during RAC.
