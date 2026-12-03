---
layout: default
title: Using OpenJML with Gradle
---

# Using OpenJML with Gradle

OpenJML is distributed as its own JDK build, not as a library jar, so there is no Gradle plugin.
Instead, Gradle `Exec` tasks call the scripts in an OpenJML release, using the project's source set
and classpath. The tasks below add

* `esc` &mdash; static checking (ESC) of the main sources; the build fails if any specification is not proved;
* `racCompile` &mdash; compiles the main sources with runtime assertion checks (RAC) into `build/openjml/rac`;
* `racRun` &mdash; runs the RAC-compiled `application.mainClass`. RAC violations are reported but do not fail the task.

The ordinary `compileJava` / `build` tasks are unchanged and still use your normal JDK.

## Setup

1. Download and unzip an OpenJML release from the [downloads page](../downloads); on macOS run its `mac-setup` once.
2. Tell Gradle where it is, by any one of
   * `gradle esc -PopenjmlHome=/path/to/openjml`
   * a line `openjmlHome=/path/to/openjml` in `gradle.properties` (or `~/.gradle/gradle.properties`)
   * the environment variable `OPENJML_HOME`
3. Add the following to `build.gradle.kts` (it assumes the `java` and `application` plugins).

```kotlin
// ---- OpenJML tasks: esc, racCompile, racRun ----

// The unzipped OpenJML release: -PopenjmlHome=..., gradle.properties, or $OPENJML_HOME
val openjmlHome = providers.gradleProperty("openjmlHome")
    .orElse(providers.environmentVariable("OPENJML_HOME")).map { file(it) }
val ext = if (System.getProperty("os.name").startsWith("Windows")) ".bat" else ""
fun openjmlScript(name: String) = openjmlHome.get().resolve(name + ext).path
val main = sourceSets["main"]

// Static checking; fails the build if any specification is not proved.
tasks.register<Exec>("esc") {
    group = "verification"
    description = "Statically checks JML specifications with OpenJML."
    val sources = main.java
    val cp = main.compileClasspath
    inputs.files(sources, cp)
    doFirst {
        commandLine(listOf(openjmlScript("openjml"), "--esc", "-cp", cp.asPath) + sources.files.map { it.path })
    }
}

// Runtime assertion checking: compile with checks into build/openjml/rac, then run.
val racClasses = layout.buildDirectory.dir("openjml/rac")
val racCompile = tasks.register<Exec>("racCompile") {
    group = "build"
    description = "Compiles with OpenJML runtime assertion checks."
    val sources = main.java
    val cp = main.compileClasspath
    inputs.files(sources, cp)
    outputs.dir(racClasses)
    doFirst {
        commandLine(listOf(openjmlScript("openjml"), "--rac", "-d", racClasses.get().asFile.path, "-cp", cp.asPath) +
            sources.files.map { it.path })
    }
}

// openjml-java runs the OpenJML JDK, which contains the RAC runtime classes.
tasks.register<Exec>("racRun") {
    group = "application"
    description = "Runs the RAC-compiled program."
    dependsOn(racCompile)
    val cp = files(racClasses) + main.runtimeClasspath
    doFirst {
        commandLine(openjmlScript("openjml-java"), "-cp", cp.asPath, application.mainClass.get())
    }
}
```

## Notes

* Other OpenJML options (for example `--progress`, `--method=...` or a different `--prover`) go in the
  `commandLine` lists, after `--esc` or `--rac`.
* Library dependencies on `compileClasspath` are passed to OpenJML; ESC uses whatever JML specifications
  those libraries provide, and the specifications of the Java library bundled with OpenJML.
* The example was tested with Gradle 9 and OpenJML 21.0.29 on macOS. Windows uses the `.bat` scripts.
