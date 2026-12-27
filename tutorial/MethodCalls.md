---
title: JML Tutorial - Method Calls
---

We have seen how to specify and verify method implementations that have
pre- and postconditions describing
the behavior of method bodies that may contain if statements and assignments.
Now let's progress to method calls.

The key point to remember is that verification in JML (and other similar
deductive verification languages and tools) is *modular by method*.
That is, each method is verified (against its own specifications) on its own;
thus, only when all methods are verified against
a consistent set of specifications across all of them can the program
as a whole be considered verified.

Consider two methods, a caller and a callee, as shown in the following diagram.

![Caller-callee verification](./tutorial1.001.png)

The callee, on the right, is a simple standalone method. When the method is
verified, the logical engine
* assumes its preconditions are true
* symbolically represents the actions of the method body
* asserts the postconditions---that is, proves that the postconditions logically follow from the preconditions and method body in every initial state allowed by the preconditions

As for the caller, it also follows the same three steps. But how do we represent the call to `callee()`? We could inline the whole callee method, but that would
become unwieldy, would not work if callee is recursive, and is not modular.
Instead, we replace the call of `callee()` in the caller's body with the
callee's
pre- and post-conditions.
When the callee is verified, then the callee's postconditions will be true
if the callee's preconditions are satisfied.
So the caller, at the point of the method call,

* must prove (assert) that the callee's preconditions hold
* and then the caller may assume that the callee's postconditions will hold (on the path where the call returns normally; if an exception was thrown, then the caller may assume that the exceptional postcondition for that type of exception holds).

As long as the callee's specifications are unchanged, the callee and the caller can be verified independently. (Thus the callee's specification is a summary of its behavior and is not affected by the callee's implementation details.)

This process is sound by induction. For the base case, it is easy to see that this process works for verifying the methods in a program that do not call anything. Then by induction soundness can be extended to those methods that call other soundly verified methods. This argument also applies when there are recursive calls, as long as it can be proved that the program terminates.

The following code is a simple example of a two-method verification.

```
{% include_relative T_CallerCallee.java %}
```

The output on verifying is given next. Note that the openjml command includes
the `--progress` option, so we receive quite a bit more output.

```
{% include_relative T_CallerCallee.out %}
```

Looking at this piece by piece:
* The method `lessThanDouble` requires non-negative inputs
with the first argument larger than the second.
It returns true if the first argument is less than double the second.
The method proves without a problem. 
The output about `lessThanDouble` is near the end of the verification listing above.
* The default constructor `T_CallerCallee()` also verifies without problem.
* The method `caller1` calls `lessThanDouble` for two test cases and checks 
that the result is what is expected. This method also verifies.
* The method `caller2` calls `lessThanDouble` with arguments that do not 
satisfy `lessThanDoouble`'s preconditions, so openjml issues a Precondition
verification error. Note that after the report of a Precondition error there
is additional information pointing to which precondition is possibly not
true and which conjunct within the precondition is false. Here it is that
`y >= 0` is false (more accurately, is not necessarily always true).
* `caller3` issues a call of `lessThanDouble` that also does not satisfy the
preconditions, so it also reports a Precondition error, this time claiming
that `x > y` is not valid.
* `caller4` makes a legitimate call to `lessThanDouble` but then states an
incorrect assertion about the result of that call, so the subsequent assertion
is reported as not verified.

A few additional points might be helpful.

Often one is working on the specifications for just one method and so one does not want to try to verify everything. 
You can specify the one method to run like this:  `openjml --esc --method=caller2 T_CallerCallee.java`

Secondly, the `--progress` option is useful to see the detail about what verified and what did not; it also puts out information as work is accomplished, so you can see what progress is being made in a long-running job. But you can also reduce the amount of output. For example, the default `--normal` option
```
openjml --esc T_CallerCallee.java
```
produces
```
{% include_relative T_CallerCallee2.out %}
```
which just shows any error messages.

If you want you can hide all the output text and just observe the exit code:
```
openjml --esc --quiet T_CallerCallee.java ; echo $?
```
produces (on a Unix variant) just the following:
```
6
```
The exit code 6 indicates that verification errors were found (but no parsing
or type-checking or command-line or system errors).

## **[Exercises](https://www.openjml.org/tutorial/exercises/MethodCallsEx.html)**

Follow the link in the above heading to work on the exercises on this topic.


## Resources
+ [T_CallerCallee file](T_CallerCallee.java)
