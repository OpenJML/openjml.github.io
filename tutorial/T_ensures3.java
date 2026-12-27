// openjml --esc T_ensures3.java
public class T_ensures3 {
  //@ requires 0 < a.length;
  //@ ensures \result == a[0];
  public int first(int[] a) {
    return a[0];
  }
}
