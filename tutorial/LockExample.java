// openjml --esc LockExample.java
public class LockExample {
    public final Object a = new Object();
    public final Object b = new Object();
    //@ public invariant a != b;

    // Callers must not hold b, else they could deadlock with another thread running update()
    //@ requires !\lockset.contains(b);
    public void update() {
        synchronized (a) {
            synchronized (b) {
                //@ assert \lockset.contains(a) && \lockset.contains(b);
            }
            //@ assert !\lockset.contains(b);
        }
    }

    // With no locks held on entry and a before b in the lock order, the greatest lock held is b
    //@ requires \lockset.isEmpty();
    //@ requires a <# b;
    public void max() {
        //@ assert \max(\lockset) == null;
        synchronized (a) {
            //@ assert \max(\lockset) == a;
            synchronized (b) {
                //@ assert \max(\lockset) == b;
            }
        }
    }

    // Without an order between a and b, the set {a, b} need not have a greatest element, and \max is unspecified
    //@ requires \lockset.isEmpty();
    public void unordered() {
        synchronized (a) {
            synchronized (b) {
                //@ assert \max(\lockset) != null; // ERROR - a and b may be unordered
            }
        }
    }

    // A synchronized method holds the lock on this in its body
    public synchronized void sync() {
        //@ assert \lockset.contains(this);
    }

    public void client() {
        synchronized (b) {
            update(); // ERROR - b is held
        }
    }
}
